-- Prove2me | solution 1 for StationaryPhase.joint_harmonic_moment
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:57:17.501273+00:00
-- url     : https://prove2.me/submissions/5c65bbcb-b3c8-44db-9b98-b9fed795f314

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace StationaryPhase

private noncomputable def addNilpotentUnit {R : Type*} [CommRing R]
    (d : R) (hd : IsNilpotent d) (u : Rˣ) : Rˣ :=
  (hd.isUnit_add_left_of_commute u.isUnit (Commute.all d (u : R))).unit

private theorem addNilpotentUnit_val {R : Type*} [CommRing R]
    (d : R) (hd : IsNilpotent d) (u : Rˣ) :
    (addNilpotentUnit d hd u : R) = (u : R) + d :=
  IsUnit.unit_spec _

private noncomputable def addNilpotentEquiv {R : Type*} [CommRing R]
    (d : R) (hd : IsNilpotent d) : Rˣ ≃ Rˣ where
  toFun := addNilpotentUnit d hd
  invFun := addNilpotentUnit (-d) hd.neg
  left_inv := by
    intro u
    apply Units.ext
    rw [addNilpotentUnit_val, addNilpotentUnit_val, add_neg_cancel_right]
  right_inv := by
    intro u
    apply Units.ext
    rw [addNilpotentUnit_val, addNilpotentUnit_val, neg_add_cancel_right]

/-- An additive character sums to zero on the units if it is nontrivial on a
nilpotent translation. -/
theorem sum_addChar_units_eq_zero_of_isNilpotent {R K : Type*} [CommRing R]
    [Fintype Rˣ] [CommRing K] [IsDomain K] (ψ : AddChar R K)
    (d : R) (hd : IsNilpotent d) (hne : ψ d ≠ 1) :
    ∑ u : Rˣ, ψ (u : R) = 0 := by
  classical
  let s := ∑ u : Rˣ, ψ (u : R)
  have he : s * ψ d = s := by
    calc
      _ = ∑ u : Rˣ, ψ ((u : R) + d) := by
        simp only [s, Finset.sum_mul, AddChar.map_add_eq_mul]
      _ = s := by
        simpa only [addNilpotentEquiv, Equiv.coe_fn_mk, addNilpotentUnit_val] using
          (addNilpotentEquiv d hd).sum_comp (fun u : Rˣ => ψ (u : R))
  have hz : s * (ψ d - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

/-- Fourier coefficients of the units modulo a square vanish off the
annihilator of translation by its square root. -/
theorem sum_stdAddChar_units_square_eq_zero {n : ℕ} [NeZero n] (c : ZMod (n * n))
    (hc : (n : ZMod (n * n)) * c ≠ 0) :
    ∑ u : (ZMod (n * n))ˣ, ZMod.stdAddChar ((u : ZMod (n * n)) * c) = 0 := by
  have hd : IsNilpotent (n : ZMod (n * n)) := by
    use 2
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  have hne : (ZMod.stdAddChar (N := n * n)).mulShift c (n : ZMod (n * n)) ≠ 1 := by
    intro h
    apply hc
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    simpa only [AddChar.mulShift_apply, mul_comm] using h
  simpa only [AddChar.mulShift_apply, mul_comm] using
    sum_addChar_units_eq_zero_of_isNilpotent (ZMod.stdAddChar.mulShift c) _ hd hne

private theorem modulus_dvd_val_of_mul_eq_zero {n : ℕ} [NeZero n] (c : ZMod (n * n))
    (h : (n : ZMod (n * n)) * c = 0) : n ∣ c.val := by
  have hd : n * n ∣ n * c.val := (ZMod.natCast_eq_zero_iff _ _).1 (by
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val])
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, Nat.eq_of_mul_eq_mul_left (NeZero.pos n) ?_⟩
  simpa only [Nat.mul_assoc] using hk

private theorem castHom_eq_zero_of_dvd_val {m n : ℕ} [NeZero n]
    (h : m ∣ n) (c : ZMod n) (hc : m ∣ c.val) : ZMod.castHom h (ZMod m) c = 0 := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hc

private theorem two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hz
  have hp := Fact.out (p := p.Prime)
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz) with h₁ | h₂
  · exact hp.ne_one h₁
  · exact hp₂ h₂

/-- For opposite CRT signs, all nonzero joint harmonics of total degree less than
both prime factors have zero sum over the units modulo the squared modulus. -/
theorem joint_harmonic_sum (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (w : ZMod ((p * q) * (p * q)))
    (hwp : ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ _)) (ZMod p) w = 1)
    (hwq : ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ _)) (ZMod q) w = -1)
    (j k : ℤ) (hband : j.natAbs + k.natAbs < min p q) :
    (∑ u : (ZMod ((p * q) * (p * q)))ˣ,
      ZMod.stdAddChar ((u : ZMod ((p * q) * (p * q))) * (2 * ((j : ZMod _) + (k : ZMod _) * w)))) =
      if j = 0 ∧ k = 0 then (Fintype.card (ZMod ((p * q) * (p * q)))ˣ : ℂ) else 0 := by
  classical
  by_cases hjk : j = 0 ∧ k = 0
  · rcases hjk with ⟨rfl, rfl⟩
    simp
  · rw [if_neg hjk]
    apply sum_stdAddChar_units_square_eq_zero
    intro h
    let c : ZMod ((p * q) * (p * q)) := 2 * ((j : ZMod _) + (k : ZMod _) * w)
    have hn : p * q ∣ c.val := modulus_dvd_val_of_mul_eq_zero c h
    have hzₚ := castHom_eq_zero_of_dvd_val
      ((dvd_mul_right p q).trans (dvd_mul_right _ _)) c ((dvd_mul_right p q).trans hn)
    have hz_q := castHom_eq_zero_of_dvd_val
      ((dvd_mul_left q p).trans (dvd_mul_right _ _)) c ((dvd_mul_left q p).trans hn)
    have hₚ : (2 : ZMod p) * ((j : ZMod p) + (k : ZMod p)) = 0 := by
      simpa only [c, map_mul, map_ofNat, map_add, map_intCast, hwp, mul_one] using hzₚ
    have h_q : (2 : ZMod q) * ((j : ZMod q) - (k : ZMod q)) = 0 := by
      simpa only [c, map_mul, map_ofNat, map_add, map_intCast, hwq, mul_neg, mul_one,
        sub_eq_add_neg] using hz_q
    have hp₁ : (p : ℤ) ∣ j + k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      rw [Int.cast_add]
      exact (mul_eq_zero.mp hₚ).resolve_left (two_ne_zero_of_odd_prime hp₂))
    have hq₁ : (q : ℤ) ∣ j - k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      rw [Int.cast_sub]
      exact (mul_eq_zero.mp h_q).resolve_left (two_ne_zero_of_odd_prime hq₂))
    have hpabs : (j + k).natAbs < (p : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact (Int.natAbs_add_le j k).trans_lt ((lt_min_iff.mp hband).1)
    have hqabs : (j - k).natAbs < (q : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact (Int.natAbs_sub_le j k).trans_lt ((lt_min_iff.mp hband).2)
    have he₁ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hp₁ hpabs
    have he₂ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hq₁ hqabs
    exact hjk ⟨by omega, by omega⟩

/-- The normalized joint Fourier moments of the two phases agree with those of
two independent uniform angles up to the stated total degree. -/
theorem joint_harmonic_moment (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (w : ZMod ((p * q) * (p * q)))
    (hwp : ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ _)) (ZMod p) w = 1)
    (hwq : ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ _)) (ZMod q) w = -1)
    (j k : ℤ) (hband : j.natAbs + k.natAbs < min p q) :
    let R := ZMod ((p * q) * (p * q))
    (∑ u : Rˣ, (ZMod.stdAddChar ((u : R) * 2)) ^ j *
      (ZMod.stdAddChar ((u : R) * (2 * w))) ^ k) / (Fintype.card Rˣ : ℂ) =
        if j = 0 ∧ k = 0 then 1 else 0 := by
  classical
  let R := ZMod ((p * q) * (p * q))
  change (∑ u : Rˣ, (ZMod.stdAddChar ((u : R) * 2)) ^ j *
      (ZMod.stdAddChar ((u : R) * (2 * w))) ^ k) / (Fintype.card Rˣ : ℂ) = _
  have hrewrite (u : Rˣ) :
      (ZMod.stdAddChar ((u : R) * 2)) ^ j *
        (ZMod.stdAddChar ((u : R) * (2 * w))) ^ k =
      ZMod.stdAddChar ((u : R) * (2 * ((j : R) + (k : R) * w))) := by
    rw [← AddChar.map_zsmul_eq_zpow, ← AddChar.map_zsmul_eq_zpow,
      ← AddChar.map_add_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    congr 1
    ring
  simp_rw [hrewrite]
  rw [joint_harmonic_sum p q hp₂ hq₂ w hwp hwq j k hband]
  have hcard : (Fintype.card Rˣ : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Rˣ ≠ 0)
  split_ifs
  · exact div_self hcard
  · exact zero_div _

end StationaryPhase

open scoped BigOperators

namespace StationaryPhase

/-- The first, second and fourth moments of twice the real parts of a finite
family on the unit circle, under vanishing of the corresponding harmonics. -/
theorem cosine_moments_of_harmonics {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1)
    (h₁ : ∑ i, z i = 0) (h₂ : ∑ i, z i ^ 2 = 0) (h₄ : ∑ i, z i ^ 4 = 0) :
    (∑ i, 2 * (z i).re) = 0 ∧
      (∑ i, (2 * (z i).re) ^ 2) = 2 * (Fintype.card ι : ℝ) ∧
      (∑ i, (2 * (z i).re) ^ 4) = 6 * (Fintype.card ι : ℝ) := by
  classical
  let starC := starRingEnd ℂ
  have hmul (i : ι) : z i * starC (z i) = 1 := by
    change z i * (starRingEnd ℂ) (z i) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i, one_pow, Complex.ofReal_one]
  have hc₁ : ∑ i, starC (z i) = 0 := by rw [← map_sum, h₁, map_zero]
  have hc₂ : ∑ i, starC (z i) ^ 2 = 0 := by
    simp only [← map_pow, ← map_sum, h₂, map_zero]
  have hc₄ : ∑ i, starC (z i) ^ 4 = 0 := by
    simp only [← map_pow, ← map_sum, h₄, map_zero]
  have hpow₁ (i : ι) : ((2 * (z i).re : ℝ) : ℂ) = z i + starC (z i) :=
    (Complex.add_conj _).symm
  have hpow₂ (i : ι) : (((2 * (z i).re) ^ 2 : ℝ) : ℂ) =
      z i ^ 2 + starC (z i) ^ 2 + 2 := by
    rw [Complex.ofReal_pow, hpow₁]
    linear_combination 2 * hmul i
  have hpow₄ (i : ι) : (((2 * (z i).re) ^ 4 : ℝ) : ℂ) =
      z i ^ 4 + starC (z i) ^ 4 + 4 * (z i ^ 2 + starC (z i) ^ 2) + 6 := by
    rw [Complex.ofReal_pow, hpow₁]
    linear_combination (4 * z i ^ 2 + 4 * starC (z i) ^ 2 + 6 * (z i * starC (z i) + 1)) *
      hmul i
  constructor
  · have hcast : (((∑ i, 2 * (z i).re) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]
      simp only [hpow₁, Finset.sum_add_distrib, h₁, hc₁, add_zero]
    exact_mod_cast hcast
  · constructor
    · have hcast : (((∑ i, (2 * (z i).re) ^ 2) : ℝ) : ℂ) =
          2 * (Fintype.card ι : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [hpow₂, Finset.sum_add_distrib, h₂, hc₂, add_zero, zero_add,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      exact_mod_cast hcast
    · have hcast : (((∑ i, (2 * (z i).re) ^ 4) : ℝ) : ℂ) =
          6 * (Fintype.card ι : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [hpow₄, Finset.sum_add_distrib, ← Finset.mul_sum, h₄, hc₄, h₂, hc₂,
          add_zero, zero_add, mul_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      exact_mod_cast hcast

/-- A finite real family bounded by two in absolute value and with second moment
two has magnitude at least one at no fewer than a third of its entries. -/
theorem card_large_of_second_moment {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hbound : ∀ i, |f i| ≤ 2) (h₂ : (∑ i, f i ^ 2) = 2 * (Fintype.card ι : ℝ)) :
    Fintype.card ι ≤ 3 * (Finset.univ.filter (fun i => 1 ≤ |f i|)).card := by
  classical
  have hpt (i : ι) : f i ^ 2 ≤ (1 : ℝ) + if 1 ≤ |f i| then 3 else 0 := by
    by_cases hi : 1 ≤ |f i|
    · rw [if_pos hi]
      have h := sq_le_sq.mpr (show |f i| ≤ |(2 : ℝ)| by simpa using hbound i)
      norm_num at h ⊢
      exact h
    · rw [if_neg hi, add_zero]
      have h := sq_le_sq.mpr (show |f i| ≤ |(1 : ℝ)| by simpa using le_of_lt (lt_of_not_ge hi))
      simpa using h
  have hsum : (∑ i, f i ^ 2) ≤ ∑ i, ((1 : ℝ) + if 1 ≤ |f i| then 3 else 0) :=
    Finset.sum_le_sum fun i _ => hpt i
  have hrhs : (∑ i, ((1 : ℝ) + if 1 ≤ |f i| then 3 else 0)) =
      (Fintype.card ι : ℝ) + 3 * ((Finset.univ.filter (fun i => 1 ≤ |f i|)).card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [h₂, hrhs] at hsum
  have h : (Fintype.card ι : ℝ) ≤ 3 * ((Finset.univ.filter (fun i => 1 ≤ |f i|)).card : ℝ) :=
    by linarith
  exact_mod_cast h

end StationaryPhase

open scoped BigOperators

namespace StationaryPhase

/-- On a finite unit group with opposite CRT signs, the omitted cosine has the
first, second and fourth moments of twice the real part of a uniform angle.
After scaling by the modulus root, at least a third of entries reach that
scale in absolute value. -/
theorem residual_cosine_moments (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : 4 < p) (hq : 4 < q) (w : ZMod ((p * q) * (p * q)))
    (hwp : ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ _)) (ZMod p) w = 1)
    (hwq : ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ _)) (ZMod q) w = -1) :
    let R := ZMod ((p * q) * (p * q))
    let N := ((p * q : ℕ) : ℝ)
    let residual := fun u : Rˣ => 2 * N * (ZMod.stdAddChar ((u : R) * (2 * w))).re
    (∑ u, residual u) = 0 ∧
      (∑ u, (residual u) ^ 2) = 2 * N ^ 2 * (Fintype.card Rˣ : ℝ) ∧
      (∑ u, (residual u) ^ 4) = 6 * N ^ 4 * (Fintype.card Rˣ : ℝ) ∧
      Fintype.card Rˣ ≤ 3 * (Finset.univ.filter (fun u => N ≤ |residual u|)).card := by
  classical
  let R := ZMod ((p * q) * (p * q))
  let z (u : Rˣ) := ZMod.stdAddChar ((u : R) * (2 * w))
  let f (u : Rˣ) := 2 * (z u).re
  let N := ((p * q : ℕ) : ℝ)
  have hp₂ : p ≠ 2 := by omega
  have hq₂ : q ≠ 2 := by omega
  have hz (u : Rˣ) : ‖z u‖ = 1 := by
    dsimp only [z]
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hFreq (k : ℕ) (hk : k ≠ 0) (hb : k < min p q) : (∑ u : Rˣ, (z u) ^ k) = 0 := by
    have hband : (0 : ℤ).natAbs + (k : ℤ).natAbs < min p q := by simpa using hb
    have h := joint_harmonic_sum p q hp₂ hq₂ w hwp hwq 0 (k : ℤ) hband
    have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk
    have hs : ∑ u : Rˣ, ZMod.stdAddChar ((u : R) * (2 * ((k : R) * w))) = 0 := by
      simpa only [Int.cast_zero, Int.cast_natCast, zero_add, true_and, if_neg hk'] using h
    rw [← hs]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1
    ring
  obtain ⟨hf₁, hf₂, hf₄⟩ := cosine_moments_of_harmonics z hz
    (by simpa using hFreq 1 (by decide) (by omega))
    (hFreq 2 (by decide) (by omega)) (hFreq 4 (by decide) (by omega))
  have hbnd (u : Rˣ) : |f u| ≤ 2 := by
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans_eq (hz u)) (by norm_num)
      _ = _ := mul_one _
  have hN : 0 < N := by
    dsimp [N]
    positivity
  change (∑ u : Rˣ, 2 * N * (z u).re) = 0 ∧
      (∑ u : Rˣ, (2 * N * (z u).re) ^ 2) = 2 * N ^ 2 * (Fintype.card Rˣ : ℝ) ∧
      (∑ u : Rˣ, (2 * N * (z u).re) ^ 4) = 6 * N ^ 4 * (Fintype.card Rˣ : ℝ) ∧
      Fintype.card Rˣ ≤ 3 * (Finset.univ.filter (fun u : Rˣ => N ≤ |2 * N * (z u).re|)).card
  have hscale (u : Rˣ) : 2 * N * (z u).re = N * f u := by dsimp [f]; ring
  simp_rw [hscale]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, show ∑ u : Rˣ, f u = 0 from hf₁, mul_zero]
  · simp_rw [mul_pow, ← Finset.mul_sum, show ∑ u : Rˣ, f u ^ 2 =
      2 * (Fintype.card Rˣ : ℝ) from hf₂]
    ring
  · simp_rw [mul_pow, ← Finset.mul_sum, show ∑ u : Rˣ, f u ^ 4 =
      6 * (Fintype.card Rˣ : ℝ) from hf₄]
    ring
  · have hfilter : Finset.univ.filter (fun u : Rˣ => N ≤ |N * f u|) =
        Finset.univ.filter (fun u : Rˣ => 1 ≤ |f u|) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_mul, abs_of_pos hN]
      nth_rw 1 [← mul_one N]
      exact mul_le_mul_iff_of_pos_left hN
    rw [hfilter]
    exact card_large_of_second_moment f hbnd hf₂

end StationaryPhase

theorem solution (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (w : ZMod ((p * q) * (p * q)))
    (hwp : ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ _)) (ZMod p) w = 1)
    (hwq : ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ _)) (ZMod q) w = -1)
    (j k : ℤ) (hband : j.natAbs + k.natAbs < min p q) :
    let R := ZMod ((p * q) * (p * q))
    (∑ u : Rˣ, (ZMod.stdAddChar ((u : R) * 2)) ^ j *
      (ZMod.stdAddChar ((u : R) * (2 * w))) ^ k) / (Fintype.card Rˣ : ℂ) =
        if j = 0 ∧ k = 0 then 1 else 0 :=
  StationaryPhase.joint_harmonic_moment p q hp₂ hq₂ w hwp hwq j k hband
