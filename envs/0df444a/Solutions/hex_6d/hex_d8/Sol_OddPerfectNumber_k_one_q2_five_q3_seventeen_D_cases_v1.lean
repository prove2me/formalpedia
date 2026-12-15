-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_seventeen_D_cases_v1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T16:04:58.342839+00:00
-- url     : https://prove2.me/submissions/16f90f9a-d94e-46fd-8e21-40e15617368c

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

lemma pure_return {p m d x r a b c e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hprod : m^2 = ((p+1)/2)*d) (hr : r.Prime) (hx : x.Prime) (hx2 : 2 < x)
    (hfac : m^2 = 3^(2*a)*5^(2*b)*r^(2*c)*x^(2*e)) (he : 0 < e)
    (hs : G 3 (2*a+1)*G 5 (2*b+1)*G r (2*c+1)*G x (2*e+1) = p*d)
    (h3 : ¬ 3 ∣ d) (h5 : ¬ 5 ∣ d) (h17 : ¬ r ∣ d) :
    p = G x (2*e+1) ∧ G 3 (2*a+1)*G 5 (2*b+1)*G r (2*c+1) = x^(2*e) := by
  have hxd (u : ℕ) (hu : u.Prime) (hd : u ∣ d) : u = x := by
    rcases d_support hu hd hprod hfac hr hx with rfl|rfl|rfl|h
    · contradiction
    · contradiction
    · contradiction
    · exact h
  have hcp : Nat.Coprime d (G x (2*e+1)) := by
    apply Nat.coprime_of_dvd
    intro u hu hd
    rw [hxd u hu hd]
    exact own_factor x (2*e) hx.one_lt
  have hret : G x (2*e+1) ∣ p := by
    apply hcp.symm.dvd_of_dvd_mul_right
    rw [← hs]
    exact dvd_mul_left _ _
  have hxg : 1 < G x (2*e+1) := by
    have h : 0 < G x (2*e) := by
      apply Finset.sum_pos
      · intro i _
        positivity
      · exact ⟨0,Finset.mem_range.mpr (by omega)⟩
    rw [G,geom_sum_succ]
    have hpos : 0 < x * G x (2*e) := Nat.mul_pos hx.pos h
    unfold G at hpos
    omega
  have eq := (hp.eq_one_or_self_of_dvd _ hret).resolve_left hxg.ne'
  refine ⟨eq.symm,?_⟩
  rw [eq, mul_comm _ p] at hs
  rw [Nat.eq_of_mul_eq_mul_left hp.pos hs]
  have hcop : Nat.Coprime x ((p+1)/2) := by
    rw [hx.coprime_iff_not_dvd]
    intro h
    have hd : x ∣ p+1 := by
      have hs : 2 * ((p+1)/2) = p+1 := by omega
      exact hs ▸ dvd_mul_of_dvd_right h 2
    rw [← eq,G,geom_sum_succ,add_assoc] at hd
    have : x ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
    exact (not_le.mpr hx2) (Nat.le_of_dvd (by decide) this)
  apply Nat.dvd_antisymm
  · have hd : Nat.Coprime d (3^(2*a)*5^(2*b)*r^(2*c)) := by
      have pr : Nat.Prime 3 := by decide
      have pv : Nat.Prime 5 := by decide
      exact (((pr.coprime_iff_not_dvd.mpr h3).pow_left _).mul_left
        ((pv.coprime_iff_not_dvd.mpr h5).pow_left _ ) |>.mul_left
        ((hr.coprime_iff_not_dvd.mpr h17).pow_left _)).symm
    apply hd.dvd_of_dvd_mul_left
    rw [← hfac,hprod]
    exact dvd_mul_left _ _
  · apply (hcop.pow_left _).dvd_of_dvd_mul_left
    rw [← hprod,hfac]
    exact dvd_mul_left _ _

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



private lemma g_relation (q n : ℕ) : q * G q (n+1) + 1 = G q (n+1) + q * q^n := by
  have h : G q (n+1) = q * G q n + 1 := geom_sum_succ
  have k : G q (n+1) = q^n + G q n := geom_sum_succ'
  nlinarith only [h, congrArg (q * ·) k]

private theorem coarse {A B C u v w : ℕ} (hA : 81 ≤ A) (hB : 25 ≤ B) (hC : 289 ≤ C)
    (h3 : 2*u+1 = 3*A) (h5 : 4*v+1 = 5*B) (h17 : 16*w+1 = 17*C) :
    60 * (A*B*C) ≤ 31 * (u*v*w) := by
  have hp : 0 < A*B*C := by positivity
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 242*A ≤ 162*u by omega)
    (show 124*B ≤ 100*v by omega)) (show 4912*C ≤ 4624*w by omega)
  nlinarith only [hp,h]

private theorem fine {A B C u v w : ℕ} (hA : 6561 ≤ A) (hB : 390625 ≤ B) (hC : 83521 ≤ C)
    (h3 : 2*u+1 = 3*A) (h5 : 4*v+1 = 5*B) (h17 : 16*w+1 = 17*C) :
    500 * (A*B*C) ≤ 251 * (u*v*w) := by
  have hp : 0 < A*B*C := by positivity
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 19682*A ≤ 13122*u by omega)
    (show 1953124*B ≤ 1562500*v by omega)) (show 1419856*C ≤ 1336336*w by omega)
  nlinarith only [hp,h]

private theorem upper {A B C u v w : ℕ} (hA : 9 ≤ A) (hB : 25 ≤ B)
    (h3 : 2*u+1 = 3*A) (h5 : 4*v+1 = 5*B) (h17 : 16*w+1 = 17*C) :
    128*(u*v*w) + 128 ≤ 255*(A*B*C) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 2*u ≤ 3*A by omega)
    (show 4*v ≤ 5*B by omega)) h17.le
  have hl := Nat.mul_le_mul (show 26 ≤ 2*u by omega) (show 124 ≤ 4*v by omega)
  nlinarith only [h,hl]

private theorem lt256 {M U q p : ℕ} (h : p+1=2*M) (hq : q*p+1=p+q*U)
    (hu : 128*U+128 ≤ 255*M) : q < 256 := by
  by_contra! he
  have h1 : 128*U + M ≤ 128*p := by omega
  have h2 := Nat.mul_le_mul_left q h1
  have h3 := Nat.mul_le_mul_right M he
  nlinarith only [h,hq,h2,h3]

private theorem cut {M U q p k : ℕ} (h : p+1=2*M) (hq : q*p+1=p+q*U)
    (hqgt : 17 < q) (hk : 0 < k) (hu : 2*k*M ≤ k*U + 2*M) : k < q := by
  by_contra! he
  have h1 := Nat.mul_le_mul_left q hu
  have h2 := Nat.mul_le_mul_right M he
  have h3 := congrArg (k * ·) hq
  have h4 := congrArg ((k*q) * ·) h
  have h5 := congrArg (k * ·) h
  have h6 := Nat.mul_le_mul_left k hqgt.le
  nlinarith only [h1,h2,h3,h4,h5,h6,hk]

private theorem pin {p q e u : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ u) (hu : u ∣ q^e) :
    q = p := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (h.trans hu))

private theorem restrictA {q e a : ℕ} (ha : 0 < a) (hq : q.Prime)
    (hlo : 17 < q) (hhi : q < 256) (hd : G 3 (2*a+1) ∣ q^e) : 4 ≤ a := by
  by_contra! hsmall
  interval_cases a
  · have := pin (p := 13) (by norm_num) hq (by decide) hd
    omega
  · have := pin (p := 11) (by norm_num) hq (by decide) hd
    omega
  · have := pin (p := 1093) (by norm_num) hq (by decide) hd
    omega

private theorem restrictB {q e b : ℕ} (hb : 0 < b) (hq : q.Prime)
    (hlo : 31 < q) (hhi : q < 256) (hd : G 5 (2*b+1) ∣ q^e) : 4 ≤ b := by
  by_contra! hsmall
  interval_cases b
  · have := pin (p := 31) (by norm_num) hq (by decide) hd
    omega
  · have := pin (p := 11) (by norm_num) hq (by decide) hd
    omega
  · have := pin (p := 19531) (by norm_num) hq (by decide) hd
    omega

private theorem restrictC {q e c : ℕ} (hc : 0 < c) (hq : q.Prime)
    (hhi : q < 256) (hd : G 17 (2*c+1) ∣ q^e) : 2 ≤ c := by
  by_contra! hsmall
  have : c = 1 := by omega
  subst c
  have := pin (p := 307) (by norm_num) hq (by decide) hd
  omega

end SourceFree

namespace SourceFree

private theorem close_branch {p q a b c e : ℕ} (hq : q.Prime) (hlo : 17 < q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p+1 = 2*(3^(2*a)*5^(2*b)*17^(2*c)))
    (hpq : p = G q (2*e+1))
    (hu : G 3 (2*a+1) * G 5 (2*b+1) * G 17 (2*c+1) = q^(2*e)) : False := by
  have h3 : 2 * G 3 (2*a+1) + 1 = 3 * 3^(2*a) := by
    have := g_relation 3 (2*a)
    omega
  have h5 : 4 * G 5 (2*b+1) + 1 = 5 * 5^(2*b) := by
    have := g_relation 5 (2*b)
    omega
  have h17 : 16 * G 17 (2*c+1) + 1 = 17 * 17^(2*c) := by
    have := g_relation 17 (2*c)
    omega
  have heq : q*p+1 = p + q*(G 3 (2*a+1) * G 5 (2*b+1) * G 17 (2*c+1)) := by
    rw [hu,hpq]
    exact g_relation q (2*e)
  have ha2 : 9 ≤ 3^(2*a) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ 2*a by omega)
  have hb2 : 25 ≤ 5^(2*b) := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ 2*b by omega)
  have hc2 : 289 ≤ 17^(2*c) := Nat.pow_le_pow_right (by decide : 0 < 17) (show 2 ≤ 2*c by omega)
  have hhi := lt256 hp heq (upper ha2 hb2 h3 h5 h17)
  have hu3 : G 3 (2*a+1) ∣ q^(2*e) := by
    rw [← hu]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu5 : G 5 (2*b+1) ∣ q^(2*e) := by
    rw [← hu]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu17 : G 17 (2*c+1) ∣ q^(2*e) := by
    rw [← hu]
    exact dvd_mul_left _ _
  have ha4 := restrictA ha hq hlo hhi hu3
  have hc4 := restrictC hc hq hhi hu17
  have ha8 : 6561 ≤ 3^(2*a) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 8 ≤ 2*a by omega)
  have hco := coarse ((show 81 ≤ 6561 by decide).trans ha8) hb2 hc2 h3 h5 h17
  have h31 : 31 < q := cut hp heq hlo (by decide) (by linarith only [hco])
  have hb4 := restrictB hb hq h31 hhi hu5
  have hb8 : 390625 ≤ 5^(2*b) := Nat.pow_le_pow_right (by decide : 0 < 5) (show 8 ≤ 2*b by omega)
  have hc' : 83521 ≤ 17^(2*c) := Nat.pow_le_pow_right (by decide : 0 < 17) (show 4 ≤ 2*c by omega)
  have hfi := fine ha8 hb8 hc' h3 h5 h17
  have h251 : 251 < q := cut hp heq hlo (by decide) (by linarith only [hfi])
  interval_cases q <;> norm_num at hq

theorem seventeen_core (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hq4prime : q4.Prime) (hq4gt : 17 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 17 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = G 3 (2*a + 1) * G 5 (2*b + 1) * G 17 (2*c + 1) * G q4 (2*e + 1))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpq : p = G q4 (2*e+1))
    (hpure : G 3 (2*a+1) * G 5 (2*b+1) * G 17 (2*c+1) = q4^(2*e)) :
    False := by
  have hd : d = q4^(2*e) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hsig, ← hglobal, hsigma, hpure, ← hpq, mul_comm]
  have hM : (p+1)/2 = 3^(2*a)*5^(2*b)*17^(2*c) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q4^(2*e) by positivity)
    rw [← hd, ← hprod, hfac, hd]
  exact close_branch hq4prime hq4gt ha hb hc (by omega) hpq hpure

end SourceFree
open SourceFree
set_option linter.unusedVariables false in
theorem solution (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 17 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 17 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 17 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 17 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h17mem : 17 ∈ (m ^ 2).primeFactors)
    (h17exp : (m ^ 2).factorization 17 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    (p + 1) / 2 = 135 ∨ (p + 1) / 2 = 225 ∨ (p + 1) / 2 = 255 ∨ (p + 1) / 2 = 289 := by
  have hs : G 3 (2*a+1)*G 5 (2*b+1)*G 17 (2*c+1)*G q4 (2*e+1) = p*d :=
    hsigma.symm.trans (hglobal.trans hsig)
  have e5 := exclude (by decide : Nat.Prime 5) (by decide) ⟨2, rfl⟩ (r := 17) (by decide)
    hp hp4 hpm hprod (by decide) hq4prime hfac hs
  have e3 := exclude (by decide : Nat.Prime 3) (by decide) ⟨1, rfl⟩ (r := 17) (by decide)
    hp hp4 hpm hprod (by decide) hq4prime hfac hs
  have e17 := exclude (by decide : Nat.Prime 17) (by decide) ⟨4, rfl⟩ (r := 17) (by decide)
    hp hp4 hpm hprod (by decide) hq4prime hfac hs
  obtain ⟨hq,hret⟩ := pure_return hp hp4 hprod (by decide : Nat.Prime 17) hq4prime (by omega) hfac he hs e3 e5 e17
  exact False.elim <| seventeen_core p m d q4 a b c e sigma hp hp4 hprod hsig hq4prime hq4gt hfac hsigma hglobal ha hb hc hq hret
