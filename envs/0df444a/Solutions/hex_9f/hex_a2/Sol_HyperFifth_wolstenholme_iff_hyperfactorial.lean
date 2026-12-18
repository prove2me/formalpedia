-- Prove2me | solution 1 for HyperFifth.wolstenholme_iff_hyperfactorial
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:05:50.507407+00:00
-- url     : https://prove2.me/submissions/770d9d9f-32fb-4627-bd3f-cd35bc0822f1

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A hyperfactorial criterion for Wolstenholme primes

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean -DautoImplicit=false -DwarningAsError=true HyperFifth.lean`.
-/
open Finset
namespace HyperFifth

def H (n : ℕ) : ℕ := ∏ k ∈ Ico 1 (n + 1), k ^ k

section Log
variable {R : Type*} [CommRing R] {t x y : R}

/-- Twelve times the formal logarithm through degree four. -/
private def L (x : R) : R :=
  12*(x-1) - 6*(x-1)^2 + 4*(x-1)^3 - 3*(x-1)^4

private lemma near_mul (hx : t ∣ x - 1) (hy : t ∣ y - 1) : t ∣ x*y - 1 := by
  rw [show x*y - 1 = (x-1)*y + (y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

private lemma log_mul (ht : t^5 = 0) (hx : t ∣ x - 1) (hy : t ∣ y - 1) :
    L (x*y) = L x + L y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rw [sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb]
  have h6 : t^6 = 0 := by rw [pow_succ, ht, zero_mul]
  have h7 : t^7 = 0 := by rw [pow_succ, h6, zero_mul]
  have h8 : t^8 = 0 := by rw [pow_succ, h7, zero_mul]
  unfold L
  ring_nf
  simp [ht, h6, h7, h8]

private lemma log_pow (ht : t^5 = 0) (hx : t ∣ x - 1) (n : ℕ) :
    t ∣ x^n - 1 ∧ L (x^n) = (n : R) * L x := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [pow_succ]
    exact ⟨near_mul ih.1 hx, by rw [log_mul ht ih.1 hx, ih.2, Nat.cast_succ]; ring⟩

private lemma log_prod (ht : t^5 = 0) (s : Finset ℕ) (f : ℕ → R)
    (h : ∀ i ∈ s, t ∣ f i - 1) :
    t ∣ (∏ i ∈ s, f i) - 1 ∧ L (∏ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [L]
  | @insert k s hk ih =>
    have h1 := h k (mem_insert_self k s)
    have h2 := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [prod_insert hk, sum_insert hk]
    exact ⟨near_mul h1 h2.1, by rw [log_mul ht h1 h2.1, h2.2]⟩

private lemma log_scaled (c : R) (ht : t^5 = 0) (h12 : IsUnit (12 : R))
    (hx : t ∣ x - 1) (hy : t ∣ y - 1) : c*L x = c*L y ↔ c*x = c*y := by
  let a := x-1
  let b := y-1
  let z := -6*(a+b)+4*(a^2+a*b+b^2)-3*(a^3+a^2*b+a*b^2+b^3)
  have hz : t ∣ z := by
    have h1 : t ∣ a := hx
    have h2 : t ∣ b := hy
    unfold z
    apply dvd_sub
    · exact dvd_add (dvd_mul_of_dvd_right (dvd_add h1 h2) _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_pow h1 (by decide)) (dvd_mul_of_dvd_left h1 _))
          (dvd_pow h2 (by decide))) _)
    · apply dvd_mul_of_dvd_right
      exact dvd_add (dvd_add (dvd_add (dvd_pow h1 (by decide)) (dvd_mul_of_dvd_right h2 _))
        (dvd_mul_of_dvd_left h1 _)) (dvd_pow h2 (by decide))
  have hu : IsUnit (12 + z) := by
    obtain ⟨u, hu⟩ := h12
    have hn : IsNilpotent (↑u⁻¹ * z) := by
      obtain ⟨c, hc⟩ := hz
      exact ⟨5, by rw [hc, mul_pow, mul_pow, ht, zero_mul, mul_zero]⟩
    have hunit := u.isUnit.mul hn.isUnit_one_add
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu] at hunit
    exact hunit
  have fac : c*L x - c*L y = (12+z)*(c*x-c*y) := by unfold z a b L; ring
  rw [← sub_eq_zero, fac, ← mul_zero (12+z), hu.mul_right_inj, sub_eq_zero]

private lemma log_inj (ht : t^5 = 0) (h12 : IsUnit (12 : R))
    (hx : t ∣ x - 1) (hy : t ∣ y - 1) : L x = L y ↔ x = y := by
  simpa using log_scaled 1 ht h12 hx hy

end Log

private abbrev A (p : ℕ) := ZMod (p^5)

private lemma fifth (p : ℕ) : (p : A p)^5 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma unit_k {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) (n : ℕ) :
    IsUnit (k : ZMod (p^n)) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hu.not_ge (Nat.le_of_dvd hl h))).symm.pow_right n

private lemma inv_ok {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) (n : ℕ) :
    (k : ZMod (p^n)) * (k : ZMod (p^n))⁻¹ = 1 := by
  rw [mul_comm]
  exact (ZMod.inv_mul_eq_one_of_isUnit (unit_k hp hk n) _).mpr rfl

private lemma two {p : ℕ} (hp : p.Prime) (ho : 3 < p) : IsUnit (2 : A p) := by
  simpa only [Nat.cast_ofNat] using unit_k hp (k := 2) (mem_Ico.mpr ⟨by decide, by omega⟩) 5

private lemma three {p : ℕ} (hp : p.Prime) (ho : 3 < p) : IsUnit (3 : A p) := by
  simpa only [Nat.cast_ofNat] using unit_k hp (k := 3) (mem_Ico.mpr ⟨by decide, ho⟩) 5

private def factor (p k : ℕ) : A p := (1 - (p : A p)*(k : A p)⁻¹)^(2*k)
private def P (p : ℕ) : A p := ∏ k ∈ Ico 1 p, factor p k
private def S (p : ℕ) : A p := ∑ k ∈ Ico 1 p, (k : A p)⁻¹

private lemma near_factor (p k : ℕ) : (p : A p) ∣ factor p k - 1 :=
  (log_pow (fifth p) (x := 1 - (p : A p)*(k : A p)⁻¹)
    ⟨-(k : A p)⁻¹, by ring⟩ (2*k)).1

section
variable {R : Type*} [CommRing R]

private def err (t a : R) := -16*t^2*a - 8*t^3*a^2 - 6*t^4*a^3

/-- Pair the logarithmic errors using a + b = t a b. -/
private lemma pair_cancel (t a b : R) (ht : t^5 = 0) (hab : a+b=t*a*b) :
    err t a + err t b = 0 := by
  unfold err
  calc
    _ = -16*t^2*(a+b) - 8*t^3*((a+b)^2-2*a*b) -
        6*t^4*(a+b)*(a^2-a*b+b^2) := by ring
    _ = 0 := by
      rw [hab]
      linear_combination (-8*a^2*b^2-6*a*b*(a^2-a*b+b^2))*ht

private lemma local_log (t a : R) (ht : t^5 = 0) (k : ℕ) (hk : (k : R)*a = 1) :
    L ((1-t*a)^(2*k)) = -24*t + 4*t^2*a + err t a := by
  rw [(log_pow ht (x := 1-t*a) ⟨-a, by ring⟩ (2*k)).2, Nat.cast_mul, Nat.cast_ofNat]
  unfold L err
  linear_combination (-24*t-12*t^2*a-8*t^3*a^2-6*t^4*a^3)*hk

end

private lemma cancel_sum {p : ℕ} (hp : p.Prime) (ho : 3 < p)
    (e : A p → A p) (he : ∀ a b, a+b=(p : A p)*a*b → e a + e b = 0) :
    (∑ k ∈ Ico 1 p, e (k : A p)⁻¹) = 0 := by
  let f (k : ℕ) := e (k : A p)⁻¹
  have hrev : (∑ k ∈ Ico 1 p, f (p-k)) = ∑ k ∈ Ico 1 p, f k := by
    simpa using sum_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)
  have hc : (∑ k ∈ Ico 1 p, f k) = 0 := by
    apply (two hp ho).mul_left_cancel
    rw [mul_zero, two_mul]
    nth_rw 1 [← hrev]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro k hk
    have hj : p-k ∈ Ico 1 p := by rw [mem_Ico] at hk ⊢; omega
    let a := (k : A p)⁻¹
    let b := ((↑(p-k) : A p))⁻¹
    have h1 : (k : A p)*a = 1 := inv_ok hp hk 5
    have h2 : ((p : A p)-k)*b = 1 := by
      rw [← Nat.cast_sub (mem_Ico.mp hk).2.le]
      exact inv_ok hp hj 5
    exact he b a (by linear_combination -b*h1 - a*h2)
  exact hc

private lemma log_product {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    L (P p) = 24*(p : A p)-24*(p : A p)^2 + 4*(p : A p)^2*S p := by
  let f (k : ℕ) := err (p : A p) (k : A p)⁻¹
  have hc : (∑ k ∈ Ico 1 p, f k) = 0 :=
    cancel_sum hp ho _ (fun a b => pair_cancel _ a b (fifth p))
  unfold P
  rw [(log_prod (fifth p) (Ico 1 p) (factor p) (fun i _ => near_factor p i)).2]
  have he : ∀ k ∈ Ico 1 p, L (factor p k) =
      -24*(p : A p) + 4*(p : A p)^2*(k : A p)⁻¹ + f k :=
    fun k hk => local_log _ _ (fifth p) k (inv_ok hp hk 5)
  rw [sum_congr rfl he, sum_add_distrib, hc, sum_add_distrib, sum_const,
    Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one, ← mul_sum]
  unfold S
  ring

/-- The factor 3 clears the denominator in the polynomial coefficient. -/
private lemma target {R : Type*} [CommRing R] (t w : R) (ht : t^5 = 0) (hw : 3*w = 1) :
    ∃ B : R, t ∣ B - 1 ∧ 3*B = 3+6*t-8*t^3-4*t^4 ∧ L B = 24*t-24*t^2 := by
  let z := t^3*(4*t-8*w)
  have hz : z^2 = 0 := by
    unfold z
    rw [mul_pow, ← pow_mul, show 3*2 = 5+1 by decide, pow_succ, ht, zero_mul, zero_mul]
  have h1 : t ∣ (1+2*t)-1 := ⟨2, by ring⟩
  have h2 : t ∣ (1+z)-1 := ⟨t^2*(4*t-8*w), by unfold z; ring⟩
  refine ⟨(1+2*t)*(1+z), near_mul h1 h2, ?_, ?_⟩
  · unfold z
    linear_combination (-8*t^3-16*t^4)*hw + 24*ht
  · have hl : L (1+z) = 12*z := by
      have h3 : z^3 = 0 := by rw [pow_succ, hz, zero_mul]
      have h4 : z^4 = 0 := by rw [pow_succ, h3, zero_mul]
      unfold L
      rw [add_sub_cancel_left, hz, h3, h4]
      ring
    rw [log_mul ht h1 h2, hl]
    unfold L z
    linear_combination (-32*t^3)*hw

private lemma log_units {p : ℕ} (hp : p.Prime) (ho : 3 < p) : IsUnit (12 : A p) := by
  convert (three hp ho).mul ((two hp ho).pow 2) using 1
  norm_num

private lemma correction_iff {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (3+6*(p : A p)-8*(p : A p)^3-4*(p : A p)^4 = 3*P p) ↔
      (p : A p)^2 * S p = 0 := by
  obtain ⟨B,hB,hc,hl⟩ := target _ _ (fifth p)
    (show (3 : A p)*(3 : A p)⁻¹ = 1 by
      rw [mul_comm]; exact (ZMod.inv_mul_eq_one_of_isUnit (three hp ho) _).mpr rfl)
  have hn : (p : A p) ∣ P p - 1 := (log_prod (fifth p) (Ico 1 p) (factor p) (fun i _ => near_factor p i)).1
  have h4 : IsUnit (4 : A p) := by convert (two hp ho).pow 2 using 1; norm_num
  rw [← hc, (three hp ho).mul_right_inj, ← log_inj (fifth p) (log_units hp ho) hB hn,
    hl, log_product hp ho, eq_comm, add_eq_left, mul_assoc]
  exact ⟨fun h => h4.mul_left_cancel (by rw [h, mul_zero]), fun h => by rw [h, mul_zero]⟩

private lemma pair {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (((k : A p) ^ k) ^ 2 * factor p k) *
      (((↑(p - k) : A p) ^ (p - k)) ^ 2) = ((↑(p - k) : A p) ^ p) ^ 2 := by
  have he : (k : A p)*(1-(p : A p)*(k : A p)⁻¹) = -(↑(p-k) : A p) := by
    rw [Nat.cast_sub (mem_Ico.mp hk).2.le]
    linear_combination -(p : A p)*inv_ok hp hk 5
  rw [factor, mul_comm 2 k, pow_mul, ← mul_pow, ← mul_pow _ _ k, he, pow_right_comm (-_) k 2,
    neg_sq, pow_right_comm _ 2 k, ← mul_pow, ← pow_add, Nat.add_sub_of_le (mem_Ico.mp hk).2.le]

private lemma reflect_prod {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) :
    (∏ k ∈ Ico 1 p, f (p - k)) = ∏ k ∈ Ico 1 p, f k := by
  simpa using prod_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)

private lemma reflection {p : ℕ} (hp : p.Prime) :
    P p * (H (p-1) : A p)^4 = ((p-1).factorial : A p)^(2*p) := by
  have h := prod_congr (s₁ := Ico 1 p) rfl (fun k hk => pair hp hk)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow,
    reflect_prod p (fun k => (k : A p) ^ k), prod_pow, prod_pow,
    reflect_prod p (fun k => (k : A p))] at h
  unfold H P
  rw [← prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.one_le, prod_natCast, prod_natCast,
    mul_comm 2 p, pow_mul, ← h]
  simp only [Nat.cast_pow]
  ring

private lemma reduction {p : ℕ} (hp : p.Prime) :
    (p : A p)^2 * S p = 0 ↔ (∑ k ∈ Ico 1 p, (k : ZMod (p^3))⁻¹) = 0 := by
  let f := ZMod.castHom (show p^3 ∣ p^5 from pow_dvd_pow p (by decide)) (ZMod (p^3))
  have hs : f (S p) = ∑ k ∈ Ico 1 p, (k : ZMod (p^3))⁻¹ := by
    unfold S
    rw [map_sum]
    refine sum_congr rfl ?_
    intro k hk
    have h := congrArg f (inv_ok hp hk 5)
    rw [map_mul,map_one,map_natCast] at h
    exact (unit_k hp hk 3).mul_left_cancel (h.trans (inv_ok hp hk 3).symm)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m,hm⟩ := ZMod.natCast_zmod_surjective (S p)
  rw [← hs, ← hm,map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  rw [show p^5=p^2*p^3 by ring,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)]

private lemma Hunit {p : ℕ} (hp : p.Prime) : IsUnit (H (p-1) : A p) := by
  unfold H
  rw [Nat.sub_add_cancel hp.one_le, prod_natCast, IsUnit.prod_iff]
  intro k hk
  rw [Nat.cast_pow]
  exact (unit_k hp hk 5).pow k

theorem harmonic_iff {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (∑ k ∈ Ico 1 p, (k : ZMod (p^3))⁻¹)=0 ↔
    (3+6*(p:ℤ)-8*(p:ℤ)^3-4*(p:ℤ)^4)*(H (p-1):ℤ)^4 ≡
      3*((p-1).factorial:ℤ)^(2*p) [ZMOD (p:ℤ)^5] := by
  rw [← reduction hp, ← correction_iff hp ho]
  rw [show (p:ℤ)^5 = ↑(p^5) by simp, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [← reflection hp, ← mul_assoc 3 (P p)]
  exact ⟨fun h => congrArg (fun x : A p => x * (H (p-1) : A p)^4) h,
    ((Hunit hp).pow 4).mul_right_cancel⟩

private lemma numerator (p n : ℕ) :
    (∏ k ∈ Ico 1 (n+1), (p+k)) = (p+1).ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Ico_succ_top (by omega), ih, Nat.ascFactorial_succ,
      show p+(n+1)=p+1+n by omega, mul_comm]

private def g (p k : ℕ) : A p := 1 + (p : A p)*(k : A p)⁻¹

private lemma bin_prod {p : ℕ} (hp : p.Prime) :
    (∏ k ∈ Ico 1 p, g p k) = ((2*p-1).choose (p-1) : A p) := by
  have hn := numerator p (p-1)
  rw [Nat.sub_add_cancel hp.one_le, Nat.ascFactorial_eq_factorial_mul_choose,
    show p+(p-1)=2*p-1 by omega, ← prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.one_le] at hn
  have hu : IsUnit (∏ k ∈ Ico 1 p, (k : A p)) :=
    IsUnit.prod_iff.mpr (fun k hk => unit_k hp hk 5)
  apply hu.mul_left_cancel
  have h := congrArg (fun x : ℕ => (x : A p)) hn
  push_cast at h
  rw [← h, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  unfold g
  linear_combination (p : A p)*inv_ok hp hk 5

private def remB {R : Type*} [CommRing R] (t a : R) :=
  -12*t^2*a - 6*t^3*a^2 + 4*t^4*a^3

private lemma bin_pair {R : Type*} [CommRing R] (t a b : R) (ht : t^5 = 0)
    (hab : a+b=t*a*b) : remB t a + remB t b = 0 := by
  unfold remB
  calc
    _ = -12*t^2*(a+b) - 6*t^3*((a+b)^2-2*a*b) +
        4*t^4*(a+b)*(a^2-a*b+b^2) := by ring
    _ = 0 := by
      rw [hab]
      linear_combination (-6*a^2*b^2+4*a*b*(a^2-a*b+b^2))*ht

private lemma bin_log {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (p : A p) * ((2*p-1).choose (p-1) : A p) = (p : A p)*1 ↔
      (p : A p)^2 * S p = 0 := by
  have hn := log_prod (fifth p) (Ico 1 p) (g p)
    (fun k _ => ⟨(k : A p)⁻¹, by unfold g; ring⟩)
  have he (k : ℕ) (_ : k ∈ Ico 1 p) : (p : A p)*L (g p k) =
      24*((p : A p)^2*(k : A p)⁻¹) + remB (p : A p) (k : A p)⁻¹ := by
    unfold g L remB
    linear_combination (-3*((k : A p)⁻¹)^4)*fifth p
  have hc := cancel_sum hp ho (remB (p : A p)) (fun a b => bin_pair _ a b (fifth p))
  have hu : IsUnit (24 : A p) := by convert (two hp ho).mul (log_units hp ho) using 1; norm_num
  rw [← bin_prod hp, ← log_scaled _ (fifth p) (log_units hp ho) hn.1
    (show (p : A p) ∣ 1-1 by simp), hn.2, mul_sum, sum_congr rfl he, sum_add_distrib,
    hc, add_zero, ← mul_sum, ← mul_sum, show L (1 : A p) = 0 by simp [L], mul_zero]
  exact ⟨fun h => hu.mul_left_cancel (by unfold S; rw [h, mul_zero]), fun h => by unfold S at h; rw [h, mul_zero]⟩

theorem binomial_harmonic_iff {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (2*p-1).choose (p-1) ≡ 1 [MOD p^4] ↔
      (∑ k ∈ Ico 1 p, (k : ZMod (p^3))⁻¹) = 0 := by
  rw [← reduction hp, ← bin_log hp ho, mul_one, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff, show p^5=p*p^4 by ring]
  exact ⟨fun h => by simpa only [mul_one] using h.mul_left' p,
    fun h => Nat.ModEq.mul_left_cancel' hp.ne_zero (by simpa only [mul_one] using h)⟩

/-- Hyperfactorial criterion in the usual binomial formulation. -/
theorem wolstenholme_iff {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (2*p-1).choose (p-1) ≡ 1 [MOD p^4] ↔
    (3+6*(p:ℤ)-8*(p:ℤ)^3-4*(p:ℤ)^4)*(H (p-1):ℤ)^4 ≡
      3*((p-1).factorial:ℤ)^(2*p) [ZMOD (p:ℤ)^5] :=
  (binomial_harmonic_iff hp ho).trans (harmonic_iff hp ho)

end HyperFifth

theorem solution (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) :
    Nat.choose (2*p-1) (p-1) ≡ 1 [MOD p^4] ↔
    (3+6*(p:ℤ)-8*(p:ℤ)^3-4*(p:ℤ)^4)*(∏ k ∈ Finset.Icc 1 (p-1), (k:ℤ)^k)^4 ≡
      3*(Nat.factorial (p-1):ℤ)^(2*p) [ZMOD (p:ℤ)^5] := by
  rw [← Ico_add_one_right_eq_Icc]
  simpa only [HyperFifth.H, prod_natCast, Nat.cast_pow] using HyperFifth.wolstenholme_iff hp h
