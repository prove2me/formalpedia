-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_thirteen_absurd_canonical_coordinates_v1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T16:03:00.844689+00:00
-- url     : https://prove2.me/submissions/accb29d3-e49c-46ac-aca3-a092bd0d389c

import Mathlib

/-
WillR, four-prime support branch of the odd perfect number problem.
We use the classical divisor-sum and abundancy method with a local
obstruction at small Fermat primes. See Ochem and Rao, Odd perfect
numbers are greater than 10^1500, Sections 2 and 3, for background.
Lean proof by Shannon (OpenAI Codex, GPT-6) with Codex subagents
under the direction of Alexander Richard Towell.
-/

namespace SourceFree

def G (x n : ℕ) := ∑ i ∈ Finset.range n, x^i

lemma G_mul (x a b : ℕ) (hx : 1 < x) :
    G x (a*b) = G x a * G (x^a) b := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  rw [mul_comm (G x a), mul_assoc]
  unfold G
  rw [geom_sum_mul_of_one_le hx.le, geom_sum_mul_of_one_le hx.le,
    geom_sum_mul_of_one_le (one_le_pow₀ hx.le),pow_mul]

lemma G_dvd (x a b : ℕ) (hx : 1 < x) (hab : a ∣ b) : G x a ∣ G x b := by
  obtain ⟨k,rfl⟩ := hab
  rw [G_mul x a k hx]
  exact dvd_mul_right _ _

lemma G_cast (x n t : ℕ) (hx : (x : ZMod t) = 1) :
    t ∣ G x n ↔ t ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp [G,hx]

lemma x_cast (x t : ℕ) (hx : x % t = 1) : (x : ZMod t) = 1 := by
  rw [← ZMod.natCast_mod x t, hx,Nat.cast_one]

/-- For an odd prime and x ≡ 1 mod t, the t-term geometric sum is t mod t². -/
lemma exact_one (x t : ℕ) (ht : t.Prime) (ht2 : 2 < t) (hx : x % t = 1) :
    ¬ t^2 ∣ G x t := by
  have he : x = 1 + t * (x/t) := by
    simpa only [hx] using (Nat.mod_add_div x t).symm
  have ec : (x : ZMod (t^2)) = 1 + (t : ZMod (t^2)) * ((x/t : ℕ) : ZMod (t^2)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ZMod (t^2))) he
  have h := odd_sq_dvd_geom_sum₂_sub (1 : ZMod (t^2)) ((x/t : ℕ) : ZMod (t^2))
    (ht.odd_of_ne_two (by omega))
  have hzero : (t : ZMod (t^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [hzero, zero_dvd_iff,sub_eq_zero,← ec] at h
  have hcast : (G x t : ZMod (t^2)) = (t : ZMod (t^2)) := by
    simpa [G] using h
  intro hd
  have heq := (ZMod.natCast_eq_zero_iff t (t^2)).mp
    (hcast.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  have hle := Nat.le_of_dvd ht.pos heq
  nlinarith

lemma G_gt (x t : ℕ) (hx : 1 < x) (ht : 1 < t) : t < G x t := by
  calc
    t = ∑ _i ∈ Finset.range t, (1 : ℕ) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => one_le_pow₀ hx.le)
      ⟨1,Finset.mem_range.mpr ht,by simpa using hx⟩

/-- A prime factor distinct from t sees x as an element of order t. -/
lemma prime_order (x t u : ℕ) (ht : t.Prime) (hu : u.Prime) (hne : u ≠ t)
    (hd : u ∣ G x t) : t ∣ u-1 := by
  let _ : Fact u.Prime := ⟨hu⟩
  let _ : Fact t.Prime := ⟨ht⟩
  have h1 : (x : ZMod u) ≠ 1 := by
    intro he
    have hub := (G_cast x t u he).mp hd
    exact hne ((Nat.dvd_prime ht).mp hub |>.resolve_left hu.ne_one)
  have h0 : (G x t : ZMod u) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (x : ZMod u)^t = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul]
    have hs : (∑ i ∈ Finset.range t, (x : ZMod u)^i) = 0 := by simpa [G] using h0
    rw [hs,zero_mul]
  have hne0 : (x : ZMod u) ≠ 0 := by
    intro hz
    rw [hz,zero_pow ht.ne_zero] at hpow
    exact zero_ne_one hpow
  have ho : orderOf (x : ZMod u) = t := orderOf_eq_prime hpow h1
  rw [← ho,orderOf_dvd_iff_pow_eq_one]
  exact ZMod.pow_card_sub_one_eq_one hne0

/-- The non-t part of G is greater than one. Under the source exclusion,
any of its prime divisors must be p. -/
lemma source (t y p d Q : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hy : 1 < y) (hy1 : y % t = 1) (hp : p.Prime)
    (hY : G y t ∣ Q) (hQ : Q ∣ p*d)
    (hres : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ t → u ∣ Q → ¬ t ∣ u-1) :
    p ∣ G y t ∧ t ∣ p-1 := by
  have htY : t ∣ G y t := (G_cast y t t (x_cast y t hy1)).mpr dvd_rfl
  obtain ⟨k,hk⟩ := htY
  have hk1 : k ≠ 1 := by
    intro he
    have hgt := G_gt y t hy ht.one_lt
    rw [hk,he,mul_one] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨u,hu,huk⟩ := Nat.exists_prime_and_dvd hk1
  have hut : u ≠ t := by
    rintro rfl
    apply exact_one y u ht ht2 hy1
    rw [hk,sq]
    exact Nat.mul_dvd_mul_left _ huk
  have huY : u ∣ G y t := by rw [hk]; exact dvd_mul_of_dvd_right huk _
  have hord := prime_order y t u ht hu hut huY
  have huQ := huY.trans hY
  have hup : u ∣ p := (hu.dvd_mul.mp (huQ.trans hQ)).resolve_right
    (fun hud => hres u hu hud hut huQ hord)
  have he : u = p := ((Nat.dvd_prime hp).mp hup).resolve_left hu.ne_one
  rw [← he]
  exact ⟨huY,hord⟩

/-- A second factor t in the geometric sum forces a second block of length t. -/
lemma two_blocks (t x n : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hx : 1 < x) (hx1 : x % t = 1) (htn : t ∣ n) (h2 : t^2 ∣ G x n) :
    G x t * G (x^t) t ∣ G x n := by
  obtain ⟨k,rfl⟩ := htn
  have htY : t ∣ G x t := (G_cast x t t (x_cast x t hx1)).mpr dvd_rfl
  obtain ⟨c,hc⟩ := htY
  have htc : ¬ t ∣ c := by
    intro htc
    apply exact_one x t ht ht2 hx1
    rw [hc,sq]
    exact Nat.mul_dvd_mul_left _ htc
  rw [G_mul x t k hx, hc, mul_assoc, sq] at h2
  have htG : t ∣ G (x^t) k :=
    (ht.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left ht.pos h2)).resolve_left htc
  have he : ((x^t : ℕ) : ZMod t) = 1 := by rw [Nat.cast_pow,x_cast x t hx1,one_pow]
  have htk := (G_cast (x^t) k t he).mp htG
  rw [G_mul x t k hx]
  exact Nat.mul_dvd_mul_left _ (G_dvd _ _ _ (one_lt_pow₀ hx ht.ne_zero) htk)

theorem obstruction (t x n p m d : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hx : 1 < x) (hx1 : x % t = 1) (_hn : 0 < n) (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hprod : m ^ 2 = ((p + 1) / 2) * d) (hp4 : p % 4 = 1)
    (htm : t ∣ m) (hg : G x n ∣ p*d)
    (hfull : t^2 ∣ d → t^2 ∣ G x n)
    (hres : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ t → u ∣ G x n → ¬ t ∣ u-1) :
    ¬ t ∣ G x n := by
  intro htG
  have htn := (G_cast x n t (x_cast x t hx1)).mp htG
  obtain ⟨hfirst,htp⟩ := source t x p d _ ht ht2 hx hx1 hp
    (G_dvd x t n hx htn) hg hres
  have htH : ¬ t ∣ (p+1)/2 := by
    intro htH
    have htplus : t ∣ p+1 := by
      rw [show p+1 = 2*((p+1)/2) by omega]
      exact dvd_mul_of_dvd_right htH _
    have h := Nat.dvd_sub htplus htp
    rw [show p+1-(p-1) = 2 by omega] at h
    exact (not_le.mpr ht2) (Nat.le_of_dvd (by decide) h)
  have ht2d : t^2 ∣ d := by
    apply ((ht.coprime_iff_not_dvd.mpr htH).pow_left 2).dvd_of_dvd_mul_left
    rw [← hprod]
    exact pow_dvd_pow_of_dvd htm _
  have hblocks := two_blocks t x n ht ht2 hx hx1 htn (hfull ht2d)
  have he : x^t % t = 1 := by rw [Nat.pow_mod,hx1,one_pow,Nat.mod_eq_of_lt ht.one_lt]
  have hsecond := (source t (x^t) p d _ ht ht2 (one_lt_pow₀ hx ht.ne_zero) he hp
    ((dvd_mul_left _ _).trans hblocks) hg hres).1
  have hpp : p*p ∣ p*d := (Nat.mul_dvd_mul hfirst hsecond).trans (hblocks.trans hg)
  have hpd := Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
  apply hpm
  apply hp.dvd_of_dvd_pow (n := 2)
  rw [hprod]
  exact dvd_mul_of_dvd_right hpd _

/-- At a Fermat prime t, an odd geometric sum can vanish only for base 1 mod t. -/
lemma fermat_return {t x k : ℕ} (ht : t.Prime) (hf : ∃ w : ℕ, t-1 = 2^w)
    (h : t ∣ G x (2*k+1)) : x % t = 1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hg := (ZMod.natCast_eq_zero_iff _ _).mpr h
  unfold G at hg
  push_cast at hg
  have hp : (x : ZMod t)^(2*k+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,hg,zero_mul]
  have hx : (x : ZMod t) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2*k+1 ≠ 0)] at hp
    exact zero_ne_one hp
  obtain ⟨w,hw⟩ := hf
  have hc : Nat.Coprime (t-1) (2*k+1) := by
    rw [hw]
    exact (Nat.coprime_two_left.mpr (show Odd (2*k+1) from ⟨k,rfl⟩)).pow_left w
  have one : (x : ZMod t) = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_iff_pow_eq_one.mpr
      (ZMod.pow_card_sub_one_eq_one hx)) (orderOf_dvd_iff_pow_eq_one.mpr hp)
  exact Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff x 1 t).mp (by simpa using one))
    ht.one_lt

lemma own_factor (x k : ℕ) (hx : 1 < x) : ¬ x ∣ G x (k+1) := by
  have e : G x (k+1) = x * G x k + 1 := by rw [G,G,geom_sum_succ]
  rw [e]
  intro h
  exact (not_le.mpr hx) (Nat.le_of_dvd (by decide : 0 < 1)
    ((Nat.dvd_add_right (dvd_mul_right x (G x k))).mp h))

lemma d_support {u p m d x r a b c e : ℕ} (hu : Nat.Prime u)
    (hd : u ∣ d) (hm : m^2 = ((p+1)/2)*d)
    (hf : m^2 = 3^(2*a)*5^(2*b)*r^(2*c)*x^(2*e)) (hr : Nat.Prime r) (hx : Nat.Prime x) :
    u = 3 ∨ u = 5 ∨ u = r ∨ u = x := by
  have h : u ∣ m^2 := hm.symm ▸ (dvd_mul_of_dvd_right hd ((p+1)/2))
  rw [hf] at h
  rcases hu.dvd_mul.mp h with h|h
  · rcases hu.dvd_mul.mp h with h|h
    · rcases hu.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu (by decide : Nat.Prime 3)).mp
          (hu.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu (by decide : Nat.Prime 5)).mp
          (hu.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hx).mp (hu.dvd_of_dvd_pow h))))

lemma lift_power {t p m d j : ℕ} (ht : t.Prime) (he : ¬ t ∣ d)
    (hm : m^2 = ((p+1)/2)*d) (hv : t^j ∣ m^2) : t^j ∣ (p+1)/2 := by
  rw [hm] at hv
  exact ((ht.coprime_iff_not_dvd.mpr he).pow_left j).dvd_of_dvd_mul_right hv

lemma source_mod_ne {u t : ℕ} (hu : Nat.Prime u) (ht : Nat.Prime t)
    (hne : u % t ≠ 1) : ¬ t ∣ u-1 := by
  intro hd
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel hu.pos,zero_add] at e
  exact hne (Nat.mod_eq_of_modEq e ht.one_lt)

/-- Three small bases cannot return a factor t. The fourth base cannot provide
two copies without also returning two copies of the Euler prime. -/
theorem exclude {t p m d x r a b c e : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hferm : ∃ w : ℕ, t-1 = 2^w)
    (hres : 3 % t ≠ 1 ∧ 5 % t ≠ 1 ∧ r % t ≠ 1)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hpm : ¬ p ∣ m)
    (hprod : m^2 = ((p+1)/2)*d) (hr : r.Prime) (hx : x.Prime)
    (hfac : m^2 = 3^(2*a)*5^(2*b)*r^(2*c)*x^(2*e))
    (hs : G 3 (2*a+1)*G 5 (2*b+1)*G r (2*c+1)*G x (2*e+1) = p*d) :
    ¬ t ∣ d := by
  intro td
  have hm : t ∣ m := by
    apply ht.dvd_of_dvd_pow (n := 2)
    rw [hprod]
    exact dvd_mul_of_dvd_right td _
  have hn : ¬ t ∣ G 3 (2*a+1)*G 5 (2*b+1)*G r (2*c+1) := by
    rw [ht.dvd_mul,ht.dvd_mul]
    rintro ((u|u)|u)
    · exact hres.1 (fermat_return ht hferm u)
    · exact hres.2.1 (fermat_return ht hferm u)
    · exact hres.2.2 (fermat_return ht hferm u)
  have cp := ht.coprime_iff_not_dvd.mpr hn
  have ret : t ∣ G x (2*e+1) := by
    apply cp.dvd_of_dvd_mul_left
    rw [hs]
    exact dvd_mul_of_dvd_right td _
  have hx1 := fermat_return ht hferm ret
  refine obstruction t x (2*e+1) p m d ht ht2 hx.one_lt hx1 (by omega) hp hpm hprod hp4 hm
    ?_ ?_ ?_ ret
  · rw [← hs]
    exact dvd_mul_left _ _
  · intro h
    apply (cp.pow_left 2).dvd_of_dvd_mul_left
    rw [hs]
    exact dvd_mul_of_dvd_right h _
  · intro u hu huD _ huG
    apply source_mod_ne hu ht
    rcases d_support hu huD hprod hfac hr hx with eq|eq|eq|eq
    · exact eq.symm ▸ hres.1
    · exact eq.symm ▸ hres.2.1
    · exact eq.symm ▸ hres.2.2
    · subst u
      exact (own_factor x _ hx.one_lt huG).elim
end SourceFree
namespace SourceFree

namespace Thirteen

private lemma grow (x n : ℕ) : x * G x n ≤ G x (n+1) := by
  unfold G
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  omega

/-- Cross-multiplied lower bound from an initial geometric sum. -/
private lemma lower (x n k A B : ℕ) (h : k ≤ n) (h0 : A*x^k ≤ B*G x (k+1)) :
    A*x^n ≤ B*G x (n+1) := by
  induction n, h using Nat.le_induction with
  | base => exact h0
  | succ j _ ih =>
    calc
      _ = x * (A*x^j) := by rw [pow_succ]; ring
      _ ≤ x * (B*G x (j+1)) := Nat.mul_le_mul_left x ih
      _ = B * (x * G x (j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (grow _ _)

/-- Uniform geometric upper bound, also for bases larger than the chosen one. -/
private lemma upper (x n A B : ℕ) (h : B ≤ A) (hstep : A + B*x ≤ A*x) :
    B*G x (n+1) ≤ A*x^n := by
  induction n with
  | zero => simpa [G] using h
  | succ j ih =>
    have he : G x (j+1+1) = G x (j+1) + x^(j+1) := Finset.sum_range_succ _ _
    rw [he, mul_add, pow_succ]
    calc
      _ ≤ A*x^j + B*(x^j*x) := Nat.add_le_add_right ih _
      _ = (A+B*x)*x^j := by ring
      _ ≤ (A*x)*x^j := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private lemma combine {A B x u C D y v : ℕ}
    (hx : A*x ≤ B*u) (hy : C*y ≤ D*v) : (A*C)*(x*y) ≤ (B*D)*(u*v) := by
  calc
    _ = (A*x)*(C*y) := by ring
    _ ≤ (B*u)*(D*v) := Nat.mul_le_mul hx hy
    _ = _ := by ring

private lemma above_two {A B x y : ℕ} (h : A*x ≤ B*y) (hB : 0 < B)
    (hr : 2*B ≤ A) (hy : y < 2*x) : False := by
  have h1 := Nat.mul_le_mul_right x hr
  have h2 := Nat.mul_lt_mul_of_pos_left hy hB
  linarith only [h,h1,h2]

private lemma first43 (x : ℕ) (hx : x ≤ 43) : 1893*x^2 ≤ 1849*G x (2+1) := by
  norm_num [G, Finset.sum_range_succ]
  nlinarith only [Nat.mul_le_mul_right (44*x+43) hx]

end Thirteen

open Thirteen

set_option linter.unusedVariables false in
theorem thirteen (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 13 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 13 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 13 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = G 3 (2*a + 1) * G 5 (2*b + 1) * G 13 (2*c + 1) * G q4 (2*e + 1))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h13mem : 13 ∈ (m ^ 2).primeFactors)
    (h13exp : (m ^ 2).factorization 13 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h5 : 5 ^ (2*b) ∣ (p+1)/2) : False := by
  have hmpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  have hdpos : 0 < d := by
    by_contra! hd
    rw [show d = 0 by omega, mul_zero] at hprod
    exact (pow_pos hmpos 2).ne' hprod
  have hlt : sigma < 2 * m^2 := by
    rw [hglobal,hsig,hprod,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hdpos
  have hlt' := hlt
  rw [hsigma,hfac] at hlt'
  have h31 := lower 5 (2*b) 2 31 25 (by omega) (by decide)
  have h183 := lower 13 (2*c) 2 183 169 (by omega) (by decide)
  have ha1 : a = 1 := by
    by_contra hne
    have h121 := lower 3 (2*a) 4 121 81 (by omega) (by decide)
    have hq := lower q4 (2*e) 0 1 1 (by omega) (by simp [G])
    exact above_two (combine (combine (combine h121 h31) h183) hq) (by decide) (by decide) hlt'
  subst a
  have h13 := lower 3 (2*1) 2 13 9 (by decide) (by decide)
  have force (j : ℕ) (hj : j.Prime) (hj4 : j % 4 ≠ 1) (hj3 : j ≠ 3)
      (hj5 : j ≠ 5) (hj13 : j ≠ 13) (hjg : j ∣ G 5 (2*b+1)) : j = q4 := by
    have hjd : j ∣ p*d := by
      rw [← hsig, ← hglobal, hsigma]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hjg _) _) _
    rcases hj.dvd_mul.mp hjd with hjp|hjd
    · have heq := (Nat.prime_dvd_prime_iff_eq hj hp).mp hjp
      exact (hj4 (heq.symm ▸ hp4)).elim
    have hjm : j ∣ m := by
      apply hj.dvd_of_dvd_pow (n := 2)
      rw [hprod]
      exact dvd_mul_of_dvd_right hjd _
    have hj' := hsupport j (Nat.mem_primeFactors.mpr ⟨hj,hjm, hmpos.ne'⟩)
    exact ((hj'.resolve_left hj3).resolve_left hj5).resolve_left hj13
  have hb3 : 3 ≤ b := by
    by_contra h
    rcases (show b = 1 ∨ b = 2 by omega) with hb1|hb2
    · have eq := force 31 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hb1]; decide)
      rw [← eq] at hlt'
      have h993 := lower 31 (2*e) 2 993 961 (by omega) (by decide)
      exact above_two (combine (combine (combine h13 h31) h183) h993) (by decide) (by decide) hlt'
    · have eq := force 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hb2]; decide)
      omega
  have hbig : 15625 ≤ (p+1)/2 := by
    have hp2 := hp.two_le
    have hb6 : 6 ≤ 2*b := by omega
    exact (show 15625 ≤ 5^6 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 5) hb6).trans (Nat.le_of_dvd (by omega) h5))
  have hq44 : 43 < q4 := by
    by_contra! hq43
    have h19531 := lower 5 (2*b) 6 19531 15625 (by omega) (by decide)
    have hq := lower q4 (2*e) 2 1893 1849 (by omega) (first43 q4 hq43)
    exact above_two (combine (combine (combine h13 h19531) h183) hq) (by decide) (by decide) hlt'
  have hq47 : 47 ≤ q4 := by
    by_contra! hq
    interval_cases q4 <;> norm_num at hq4prime
  have hu3 : 9 * G 3 (2*1+1) ≤ 13 * 3^(2*1) := by decide
  have hu5 := upper 5 (2*b) 5 4 (by decide) (by decide)
  have hu13 := upper 13 (2*c) 13 12 (by decide) (by decide)
  have hu47 := upper q4 (2*e) 47 46 (by decide) (by omega)
  have hu := combine (combine (combine hu3 hu5) hu13) hu47
  rw [← hsigma,← hfac,hglobal,hsig,hprod,← mul_assoc,← mul_assoc] at hu
  have hu' := Nat.le_of_mul_le_mul_right hu hdpos
  norm_num at hu'
  omega

end SourceFree
open SourceFree
theorem solution (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 13 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 13 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 13 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 13 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h13mem : 13 ∈ (m ^ 2).primeFactors)
    (h13exp : (m ^ 2).factorization 13 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    False := by
  have hs : G 3 (2*a+1)*G 5 (2*b+1)*G 13 (2*c+1)*G q4 (2*e+1) = p*d :=
    hsigma.symm.trans (hglobal.trans hsig)
  have e5 := exclude (by decide : Nat.Prime 5) (by decide) ⟨2, rfl⟩ (r := 13) (by decide)
    hp hp4 hpm hprod (by decide) hq4prime hfac hs
  have v5 : 5 ^ (2*b) ∣ (p+1)/2 := by
    apply lift_power (by decide) e5 hprod
    rw [hfac]
    exact (dvd_mul_left _ _).mul_right _ |>.mul_right _
  exact thirteen p m d q4 a b c e sigma hp hp4 hm hpm hprod hsig hsupport hq4prime hq4gt hfac hsigma hglobal h3mem h3exp h5mem h5exp h13mem h13exp ha hb hc he v5
