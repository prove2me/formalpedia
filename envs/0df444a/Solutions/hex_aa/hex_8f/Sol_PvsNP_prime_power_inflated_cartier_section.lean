-- Prove2me | solution 1 for PvsNP.prime_power_inflated_cartier_section
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:48:49.355085+00:00
-- url     : https://prove2.me/submissions/697dabc3-6825-48c5-987e-28ceb14350ba

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.CartierLinearSweep

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Select a vector residue class of exponent coordinates, then divide the
selected exponent offsets by the common radix. -/
noncomputable def cartier (q : ℕ) (d : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun k => coeff (q • k + d) P

@[simp] theorem coeff_cartier (q : ℕ) (d k : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    coeff k (cartier q d P) = coeff (q • k + d) P := rfl

/-- Simultaneous residue extraction commutes with a second factor whose
exponents are all stretched by the radix. -/
theorem cartier_expand_mul (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (F G : MvPowerSeries σ R) :
    cartier q d (F * expand q hq G) = cartier q d F * G := by
  classical
  ext k
  rw [coeff_cartier, coeff_mul, coeff_mul]
  let emb : ((σ →₀ ℕ) × (σ →₀ ℕ)) ↪ ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    ⟨fun x => (q • x.1 + d, q • x.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ eq
      apply Prod.ext
      · exact (nsmul_right_inj hq).mp (add_right_cancel (congrArg Prod.fst eq))
      · exact (nsmul_right_inj hq).mp (congrArg Prod.snd eq)⟩
  let small := Finset.HasAntidiagonal.antidiagonal k
  let large := Finset.HasAntidiagonal.antidiagonal (q • k + d)
  let g := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
    coeff x.1 F * coeff x.2 (expand q hq G)
  change (∑ x ∈ large, g x) =
    ∑ x ∈ small, coeff x.1 (cartier q d F) * coeff x.2 G
  have included : small.map emb ⊆ large := by
    intro x hx
    obtain ⟨⟨a, b⟩, hsum, rfl⟩ := Finset.mem_map.mp hx
    have h : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change q • a + d + q • b = q • k + d
    rw [← h, nsmul_add]
    ac_rfl
  have onlyMapped (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ large) (notMap : x ∉ small.map emb) :
      g x = 0 := by
    by_cases divisible : ∀ i, q ∣ x.2 i
    · exfalso
      let j : σ →₀ ℕ := x.2.mapRange (fun z => z / q) (Nat.zero_div q)
      have xj : q • j = x.2 := by
        ext i
        simp only [j, Finsupp.nsmul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (divisible i)
      have eq : x.1 + x.2 = q • k + d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have less : j ≤ k := by
        intro i
        by_contra! bad
        have scale : q * (k i + 1) ≤ q * j i := Nat.mul_le_mul_left q bad
        have sum := congrArg (fun s : σ →₀ ℕ => s i) eq
        have scaled := congrArg (fun s : σ →₀ ℕ => s i) xj
        simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id] at sum scaled
        rw [Nat.mul_add, Nat.mul_one] at scale
        have smallDigit := bounded i
        omega
      apply notMap
      refine Finset.mem_map.mpr ⟨(k-j, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le less), ?_⟩
      apply Prod.ext
      · change q • (k-j) + d = x.1
        apply add_right_cancel (b := x.2)
        rw [eq, ← xj]
        calc
          q • (k-j) + d + q • j = q • ((k-j) + j) + d := by rw [nsmul_add]; ac_rfl
          _ = q • k + d := by rw [tsub_add_cancel_of_le less]
      · exact xj
    · push Not at divisible
      obtain ⟨i, hd⟩ := divisible
      simp [g, coeff_expand_of_not_dvd _ _ _ hd]
  rw [← Finset.sum_subset included onlyMapped, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change coeff (q • x.1 + d) F * coeff (q • x.2) (expand q hq G) = _
  rw [coeff_expand_smul, coeff_cartier]

/-- A denominator fixed by radix Frobenius stays fixed after taking a
residue of a quotient. Only its numerator changes. -/
theorem cartier_quotient_step (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (P Q I : MvPowerSeries σ R) (inverse : Q * I = 1)
    (frobenius : expand q hq Q = Q ^ q) :
    cartier q d (P * I) = cartier q d (P * Q ^ (q - 1)) * I := by
  have expandedInverse : Q ^ q * expand q hq I = 1 := by
    rw [← frobenius, ← map_mul, inverse, map_one]
  have prevPow : Q ^ (q - 1) * Q = Q ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have liftNumerator : P * I = (P * Q ^ (q - 1)) * expand q hq I := by
    calc
      P * I = ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) := by
        rw [show ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) =
          (P * ((Q ^ (q - 1) * Q) * expand q hq I)) * I by ac_rfl,
          prevPow, expandedInverse, mul_one]
      _ = _ := by rw [inverse, mul_one]
  rw [liftNumerator, cartier_expand_mul q hq d bounded]


/-- Coordinatewise support bound on a numerator or denominator. -/
def Fits (cap : σ → ℕ) (P : MvPowerSeries σ R) : Prop :=
  ∀ k i, cap i < k i → coeff k P = 0

theorem fits_mul {a b : σ → ℕ} {F G : MvPowerSeries σ R} (hF : Fits a F) (hG : Fits b G) :
    Fits (fun i => a i + b i) (F * G) := by
  classical
  intro n i overflow
  change a i + b i < n i at overflow
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have total := congrArg (fun e : σ →₀ ℕ => e i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hz)
  simp only [Finsupp.add_apply] at total
  by_cases hl : a i < z.1 i
  · rw [hF _ _ hl, zero_mul]
  · have hr : b i < z.2 i := by omega
    rw [hG _ _ hr, mul_zero]

theorem fits_pow {cap : σ → ℕ} {Q : MvPowerSeries σ R} (hQ : Fits cap Q) (m : ℕ) :
    Fits (fun i => m * cap i) (Q ^ m) := by
  classical
  induction m with
  | zero =>
    intro n i overflow
    have neq : n ≠ 0 := by
      intro h
      simp [h] at overflow
    rw [pow_zero, coeff_one, if_neg neq]
  | succ m ih =>
    rw [pow_succ]
    simpa only [Nat.succ_mul] using fits_mul ih hQ

/-- The finite coefficient box for the numerator is invariant under the
residue step at a fixed denominator. -/
theorem fits_cartier_numerator {cap : σ → ℕ} {P Q : MvPowerSeries σ R}
    (hP : Fits cap P) (hQ : Fits cap Q)
    (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) :
    Fits cap (cartier q d (P * Q ^ (q - 1))) := by
  have transfer := fits_mul hP (fits_pow hQ (q - 1))
  have bound (i : σ) : cap i + (q - 1) * cap i = q * cap i := by
    conv_rhs => rw [show q = q - 1 + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul, add_comm]
  intro n i out
  rw [coeff_cartier]
  apply transfer _ i
  simp only [bound, Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  exact (Nat.mul_lt_mul_of_pos_left out (Nat.pos_of_ne_zero hq)).trans_le
    (Nat.le_add_right _ _)

/-- For a radix that is a power of the characteristic and acts trivially
on coefficients, the denominator really has the needed Frobenius identity. -/
theorem expand_eq_power_of_fixed_coefficients (p b : ℕ) [ExpChar R p] (hp : p ≠ 0)
    (fixed : ∀ x : R, x ^ p ^ b = x) (Q : MvPowerSeries σ R) :
    expand (p ^ b) (pow_ne_zero b hp) Q = Q ^ p ^ b := by
  have h : iterateFrobenius R p b = RingHom.id R := RingHom.ext fun x => fixed x
  simpa only [h, map_id, RingHom.id_apply] using
    map_iterateFrobenius_expand p hp Q b

theorem finite_field_cartier_quotient_step {K : Type*} [Field K] [Fintype K]
    (p b : ℕ) [ExpChar K p] (hp : p ≠ 0) (size : Fintype.card K = p ^ b)
    (d : σ →₀ ℕ) (bounded : ∀ i, d i < p ^ b)
    (P Q I : MvPowerSeries σ K) (inverse : Q * I = 1) :
    cartier (p ^ b) d (P * I) = cartier (p ^ b) d (P * Q ^ (p ^ b - 1)) * I := by
  apply cartier_quotient_step (p ^ b) (pow_ne_zero b hp) d bounded P Q I inverse
  apply expand_eq_power_of_fixed_coefficients p b hp
  intro x
  rw [← size, FiniteField.pow_card]

end PvsNP.CartierLinearSweep

set_option autoImplicit false

namespace PvsNP.PrimePowerCartier

open MvPowerSeries
open PvsNP.CartierLinearSweep

variable {σ R : Type*} [CommRing R]

/-- Successive radix powers lift the input congruence by one prime-power digit. -/
theorem power_congruence_lifts (p k : ℕ) (A B : R) (base : (p : R) ∣ A - B) :
    (p : R) ^ (k + 1) ∣ A ^ (p ^ k) - B ^ (p ^ k) :=
  dvd_sub_pow_of_dvd_sub base k

/-- Over a ring killed by the indicated prime power, a denominator that
satisfies the residue Frobenius congruence has an exact inflated denominator. -/
theorem inflated_expand (p k : ℕ) (hp : p ≠ 0) (Q : MvPowerSeries σ R)
    (base : (p : MvPowerSeries σ R) ∣ Q ^ p - expand p hp Q)
    (vanish : (p : MvPowerSeries σ R) ^ (k + 1) = 0) :
    expand p hp (Q ^ (p ^ k)) = (Q ^ (p ^ k)) ^ p := by
  have lifted := power_congruence_lifts p k (Q ^ p) (expand p hp Q) base
  rw [vanish, zero_dvd_iff, sub_eq_zero, ← pow_mul, Nat.mul_comm p, pow_mul] at lifted
  rw [map_pow]
  exact lifted.symm

/-- The denominator Frobenius congruence modulo the residue prime holds
coefficientwise over an arbitrary prime-power residue ring. -/
theorem zmod_residue_expand_dvd {p : ℕ} [Fact p.Prime] (k : ℕ)
    (Q : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (hp : p ≠ 0) :
    (p : MvPowerSeries σ (ZMod (p ^ (k + 1)))) ∣ Q ^ p - expand p hp Q := by
  classical
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp⟩
  let reduce : ZMod (p ^ (k + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  let F := Q ^ p - expand p hp Q
  have H : MvPowerSeries.map reduce F = 0 := by
    have e : expand p hp (MvPowerSeries.map reduce Q) = (MvPowerSeries.map reduce Q) ^ p := by
      simpa only [pow_one] using
        (expand_eq_power_of_fixed_coefficients p 1 hp
          (fun x : ZMod p => by simpa only [pow_one] using ZMod.pow_card x)
          (MvPowerSeries.map reduce Q))
    change MvPowerSeries.map reduce (Q ^ p - expand p hp Q) = 0
    rw [map_sub, map_pow, map_expand, e, sub_self]
  have factor (d : σ →₀ ℕ) : (p : ZMod (p ^ (k + 1))) ∣ coeff d F := by
    let c := coeff d F
    have hc : reduce c = 0 := by
      change reduce (coeff d F) = 0
      rw [← coeff_map, H, coeff_zero]
    have hn : (c.val : ZMod p) = 0 := by
      rw [← map_natCast reduce c.val, ZMod.natCast_zmod_val, hc]
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff c.val p).mp hn
    refine ⟨(j : ZMod (p ^ (k + 1))), ?_⟩
    change c = _
    conv_lhs => rw [← ZMod.natCast_zmod_val c, hj, Nat.cast_mul]
  choose g hg using factor
  let G : MvPowerSeries σ (ZMod (p ^ (k + 1))) := g
  refine ⟨G, ?_⟩
  ext d
  rw [← map_natCast (C : ZMod (p ^ (k + 1)) →+* MvPowerSeries σ (ZMod (p ^ (k + 1)))) p,
    coeff_C_mul]
  exact hg d

/-- An inflated denominator is an exact Frobenius denominator even when
the original coefficient ring is not a field. -/
theorem zmod_inflated_expand {p : ℕ} [Fact p.Prime] (k : ℕ)
    (Q : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (hp : p ≠ 0) :
    expand p hp (Q ^ (p ^ k)) = (Q ^ (p ^ k)) ^ p := by
  apply inflated_expand p k hp Q (zmod_residue_expand_dvd k Q hp)
  rw [← map_natCast (C : ZMod (p ^ (k + 1)) →+* MvPowerSeries σ (ZMod (p ^ (k + 1)))) p,
    ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

/-- A Cartier step over the prime-power residue ring, with the fixed
inflated denominator retained and only the numerator transformed. -/
theorem zmod_cartier_step {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1) :
    cartier p d (P * Inv ^ (p ^ k)) =
      cartier p d (P * (Q ^ (p ^ k)) ^ (p - 1)) * Inv ^ (p ^ k) := by
  apply cartier_quotient_step p hp d digits P (Q ^ (p ^ k)) (Inv ^ (p ^ k))
  · rw [← mul_pow, inverse, one_pow]
  · exact zmod_inflated_expand k Q hp

/-- The original rational series is represented with the inflated
denominator by multiplying its numerator by the complementary power. -/
theorem inflate_original (p k : ℕ) (hp : p ≠ 0)
    (P Q Inv : MvPowerSeries σ R) (inverse : Q * Inv = 1) :
    P * Inv = (P * Q ^ (p ^ k - 1)) * Inv ^ (p ^ k) := by
  have h : p ^ k - 1 + 1 = p ^ k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp))
  have invPow : Inv ^ (p ^ k) = Inv ^ (p ^ k - 1) * Inv := by rw [← pow_succ, h]
  calc
    _ = P * (Q * Inv) ^ (p ^ k - 1) * Inv := by rw [inverse, one_pow, mul_one]
    _ = (P * Q ^ (p ^ k - 1)) * Inv ^ (p ^ k) := by
      rw [mul_pow, invPow]
      ac_rfl

/-- Both the inflated numerator and denominator live in the same enlarged
coefficient box when the original numerator and denominator share a bound. -/
theorem inflated_fits (p k : ℕ) (hp : p ≠ 0) {cap : σ → ℕ}
    {P Q : MvPowerSeries σ R} (num : Fits cap P) (den : Fits cap Q) :
    Fits (fun i => p ^ k * cap i) (P * Q ^ (p ^ k - 1)) ∧
      Fits (fun i => p ^ k * cap i) (Q ^ (p ^ k)) := by
  refine ⟨?_, fits_pow den _⟩
  have h : p ^ k - 1 + 1 = p ^ k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp))
  have eq (i : σ) : cap i + (p ^ k - 1) * cap i = p ^ k * cap i := by
    calc
      _ = (p ^ k - 1) * cap i + cap i := Nat.add_comm _ _
      _ = (p ^ k - 1 + 1) * cap i := (Nat.succ_mul ..).symm
      _ = _ := by rw [h]
  simpa only [eq] using fits_mul num (fits_pow den (p ^ k - 1))

/-- The enlarged box remains invariant at every radix digit. -/
theorem inflated_cartier_fits (p k : ℕ) (hp : p ≠ 0) (d : σ →₀ ℕ) {cap : σ → ℕ}
    {P Q : MvPowerSeries σ R} (num : Fits (fun i => p ^ k * cap i) P) (den : Fits cap Q) :
    Fits (fun i => p ^ k * cap i) (cartier p d (P * (Q ^ (p ^ k)) ^ (p - 1))) :=
  fits_cartier_numerator num (fits_pow den _) p hp d

end PvsNP.PrimePowerCartier

theorem solution {σ : Type} {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1) :
    let sectionAt : MvPowerSeries σ (ZMod (p ^ (k + 1))) →
        MvPowerSeries σ (ZMod (p ^ (k + 1))) :=
      fun S n => MvPowerSeries.coeff (p • n + d) S
    sectionAt (P * Inv ^ (p ^ k)) =
      sectionAt (P * (Q ^ (p ^ k)) ^ (p - 1)) * Inv ^ (p ^ k) := by
  exact PvsNP.PrimePowerCartier.zmod_cartier_step k hp d digits P Q Inv inverse
