-- Prove2me | solution 1 for Chemotaxis.Paper1.fourProfileFluxQuotient_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:46.149636+00:00
-- url     : https://prove2.me/submissions/709a20db-e259-4418-a175-62e823a622e5

import Definitions.hex_61.hex_07.Def_Chemotaxis_Paper1_WholeLineCauchyLocalExistence
import Definitions.hex_93.hex_9e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedFluxDQ
import Mathlib
import Theorems.hex_42.hex_e9.Thm_Chemotaxis_Paper1_four_profile_secant_difference_bound_of_two_le
import Theorems.hex_58.hex_33.Thm_Chemotaxis_Paper1_four_profile_secant_relative_increment_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
theorem meanCoefficient_abs_le
    {beta M s r : ℝ} (hbeta : 1 ≤ beta) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r| ≤ beta * M ^ (beta - 1) := by
  have hLip := rpow_m_lipschitz_on_Icc hbeta hM
  have hL0 : 0 ≤ rpowLip beta M := rpowLip_nonneg hbeta hM
  have hdist := hLip hs hr
  rw [edist_dist, edist_dist] at hdist
  have hpow : |s ^ beta - r ^ beta| ≤ rpowLip beta M * |s - r| := by
    have hdist' : dist (s ^ beta) (r ^ beta) ≤
        (Real.toNNReal (rpowLip beta M) : ℝ) * dist s r := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
      exact hdist
    rw [Real.coe_toNNReal _ hL0] at hdist'
    simpa [Real.dist_eq] using hdist'
  by_cases hsr : s = r
  · rw [meanCoefficient, if_pos hsr, abs_of_nonneg
        (mul_nonneg (le_trans zero_le_one hbeta)
          (Real.rpow_nonneg hs.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 (by linarith))
      (le_trans zero_le_one hbeta)
  · rw [meanCoefficient, if_neg hsr, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr))).2
    simpa [rpowLip] using hpow
end Chemotaxis.Paper1
end
end

section
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact matched-secant identity for two pairs of profiles. -/
theorem four_profile_power_sub_identity
    (beta a2 b2 a1 b1 : ℝ) :
    (a2 ^ beta - b2 ^ beta) - (a1 ^ beta - b1 ^ beta) =
      meanCoefficient beta a2 a1 *
          ((a2 - b2) - (a1 - b1)) +
        (meanCoefficient beta a2 a1 -
            meanCoefficient beta b2 b1) * (b2 - b1) := by
  have ha := meanCoefficient_mul_sub beta a2 a1
  have hb := meanCoefficient_mul_sub beta b2 b1
  calc
    (a2 ^ beta - b2 ^ beta) - (a1 ^ beta - b1 ^ beta) =
        (a2 ^ beta - a1 ^ beta) - (b2 ^ beta - b1 ^ beta) := by ring
    _ = meanCoefficient beta a2 a1 * (a2 - a1) -
          meanCoefficient beta b2 b1 * (b2 - b1) := by rw [ha, hb]
    _ = meanCoefficient beta a2 a1 *
          ((a2 - b2) - (a1 - b1)) +
        (meanCoefficient beta a2 a1 -
          meanCoefficient beta b2 b1) * (b2 - b1) := by ring
/-- Matched four-profile finite-difference estimate for `1 < m < 2`.
The lower-order term is linear in the perturbation because the reference
increment is controlled relative to the positive reference segment. -/
theorem four_profile_power_quotient_bound
    {m M B h a2 b2 a1 b1 : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤ B * (tau * b2 + (1 - tau) * b1)) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by
  have hm : 1 ≤ m := hm1.le
  have hm0 : 0 ≤ m := le_trans zero_le_one hm
  have hMq0 : 0 ≤ M ^ (m - 1) := Real.rpow_nonneg hM _
  have hA := meanCoefficient_abs_le
    (beta := m) (M := M) (s := a2) (r := a1) hm hM ha2 ha1
  have hsec := four_profile_secant_relative_increment_bound
    hm1 hm2 hM hB ha2 hb2 ha1 hb1 hb2pos hb1pos hrelative
  have hid := four_profile_power_sub_identity m a2 b2 a1 b1
  have hquot :
      ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
        meanCoefficient m a2 a1 *
            (((a2 - b2) - (a1 - b1)) / h) +
          (meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1) * ((b2 - b1) / h) := by
    rw [hid]
    ring
  rw [hquot]
  calc
    |meanCoefficient m a2 a1 *
          (((a2 - b2) - (a1 - b1)) / h) +
        (meanCoefficient m a2 a1 -
            meanCoefficient m b2 b1) * ((b2 - b1) / h)|
        ≤ |meanCoefficient m a2 a1 *
              (((a2 - b2) - (a1 - b1)) / h)| +
            |(meanCoefficient m a2 a1 -
                meanCoefficient m b2 b1) * ((b2 - b1) / h)| :=
          abs_add_le _ _
    _ = |meanCoefficient m a2 a1| *
            |((a2 - b2) - (a1 - b1)) / h| +
          |meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1| * |(b2 - b1) / h| := by
        rw [abs_mul, abs_mul]
    _ ≤ (m * M ^ (m - 1)) *
            |((a2 - b2) - (a1 - b1)) / h| +
          m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hsec
/-- Matched four-profile quotient estimate in the `m ≥ 2` branch. -/
theorem four_profile_power_quotient_bound_of_two_le
    {m M DU h a2 b2 a1 b1 : ℝ}
    (hm2 : 2 ≤ m) (hM : 0 ≤ M) (hDU : 0 ≤ DU)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hbase : |(b2 - b1) / h| ≤ DU) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        (m * (m - 1) * M ^ (m - 2) * DU) *
          (|a1 - b1| + |a2 - b2|) := by
  have _ := hDU
  have hm : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hA := meanCoefficient_abs_le
    (beta := m) (M := M) (s := a2) (r := a1) hm hM ha2 ha1
  have hsec := four_profile_secant_difference_bound_of_two_le
    hm2 hM ha2 hb2 ha1 hb1
  have hsecUpper0 :
      0 ≤ m * (m - 1) * M ^ (m - 2) *
        (|a1 - b1| + |a2 - b2|) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hm0 (by linarith))
        (Real.rpow_nonneg hM _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hid := four_profile_power_sub_identity m a2 b2 a1 b1
  have hquot :
      ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
        meanCoefficient m a2 a1 *
            (((a2 - b2) - (a1 - b1)) / h) +
          (meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1) * ((b2 - b1) / h) := by
    rw [hid]
    ring
  rw [hquot]
  calc
    |meanCoefficient m a2 a1 *
          (((a2 - b2) - (a1 - b1)) / h) +
        (meanCoefficient m a2 a1 -
            meanCoefficient m b2 b1) * ((b2 - b1) / h)|
        ≤ |meanCoefficient m a2 a1| *
              |((a2 - b2) - (a1 - b1)) / h| +
            |meanCoefficient m a2 a1 -
                meanCoefficient m b2 b1| * |(b2 - b1) / h| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
    _ ≤ (m * M ^ (m - 1)) *
            |((a2 - b2) - (a1 - b1)) / h| +
          (m * (m - 1) * M ^ (m - 2) *
            (|a1 - b1| + |a2 - b2|)) * DU := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
          (mul_le_mul hsec hbase (abs_nonneg _)
            hsecUpper0)
    _ = m * M ^ (m - 1) *
            |((a2 - b2) - (a1 - b1)) / h| +
          (m * (m - 1) * M ^ (m - 2) * DU) *
            (|a1 - b1| + |a2 - b2|) := by ring
/-- At `m = 1`, the matched power quotient is exactly the perturbation
difference quotient. -/
theorem four_profile_power_quotient_eq_of_m_eq_one
    {m h a2 b2 a1 b1 : ℝ} (hm : m = 1) :
    ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
      ((a2 - b2) - (a1 - b1)) / h := by
  subst m
  simp only [Real.rpow_one]
/-- Unified matched four-profile power quotient estimate for every `m ≥ 1`.
The subquadratic branch consumes the relative wave-increment estimate; the
superquadratic branch only consumes an absolute wave quotient bound. -/
theorem four_profile_power_quotient_bound_of_one_le
    {m M Brel DU h a2 b2 a1 b1 : ℝ}
    (hm : 1 ≤ m) (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hbase : |(b2 - b1) / h| ≤ DU)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤
        Brel * (tau * b2 + (1 - tau) * b1)) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        (if m < 2 then m * Brel * M ^ (m - 1)
          else m * (m - 1) * M ^ (m - 2) * DU) *
          (|a1 - b1| + |a2 - b2|) := by
  by_cases hmone : m = 1
  · have heq := four_profile_power_quotient_eq_of_m_eq_one
      (h := h) (a2 := a2) (b2 := b2) (a1 := a1) (b1 := b1) hmone
    subst m
    rw [heq]
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one,
      if_pos (by norm_num : (1 : ℝ) < 2)]
    exact le_add_of_nonneg_right <|
      mul_nonneg hBrel (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · have hm1 : 1 < m := lt_of_le_of_ne hm (Ne.symm hmone)
    by_cases hmlt : m < 2
    · rw [if_pos hmlt]
      exact four_profile_power_quotient_bound
        hm1 hmlt hM hBrel ha2 hb2 ha1 hb1 hb2pos hb1pos hrelative
    · have hm2 : 2 ≤ m := le_of_not_gt hmlt
      rw [if_neg hmlt]
      exact four_profile_power_quotient_bound_of_two_le
        hm2 hM hDU ha2 hb2 ha1 hb1 hbase
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    (p : CMParams) {M Brel DU h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    {a2 b2 a1 b1 : ℝ → ℝ}
    (ha2 : IsCUnifBdd a2) (hb2 : IsCUnifBdd b2)
    (ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M)
    (hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M)
    (ha1_mem : ∀ x, a1 x ∈ Set.Icc (0 : ℝ) M)
    (hb1_mem : ∀ x, b1 x ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : ∀ x, 0 < b2 x) (hb1pos : ∀ x, 0 < b1 x)
    (hbase : ∀ x, |(b2 x - b1 x) / h| ≤ DU)
    (hbase_resolver : ∀ x,
      |(deriv (frozenElliptic p b2) x -
        deriv (frozenElliptic p b1) x) / h| ≤ 2 * M ^ p.γ)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 x - b1 x) / h| ≤
        Brel * (tau * b2 x + (1 - tau) * b1 x)) :
    ∀ x,
      |fourProfileFluxQuotient p h a2 b2 a1 b1 x| ≤
        (3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) *
            |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| +
        (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
            2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) *
            fourProfilePerturbationSum a2 b2 a1 b1 x +
        (fourProfilePowerLinearConstant p.m M * DU) *
            |deriv (frozenElliptic p a2) x -
              deriv (frozenElliptic p b2) x| +
        M ^ p.m *
            |fourProfileResolverGradient p a2 a1 b2 b1 x / h| := by
  intro x
  let Am : ℝ := fourProfilePowerLinearConstant p.m M
  let Cm : ℝ := fourProfilePowerLowerConstant p.m M Brel DU
  let V : ℝ := M ^ p.γ
  let P2 : ℝ := a2 x ^ p.m - b2 x ^ p.m
  let P1 : ℝ := a1 x ^ p.m - b1 x ^ p.m
  let D2 : ℝ := deriv (frozenElliptic p a2) x -
    deriv (frozenElliptic p b2) x
  let G : ℝ := fourProfileResolverGradient p a2 a1 b2 b1 x / h
  let q : ℝ := fourProfilePerturbationQuotient h a2 b2 a1 b1 x
  let wsum : ℝ := fourProfilePerturbationSum a2 b2 a1 b1 x
  have hAm0 : 0 ≤ Am := by
    dsimp [Am, fourProfilePowerLinearConstant]
    exact mul_nonneg (le_trans zero_le_one p.hm)
      (Real.rpow_nonneg hM _)
  have hCm0 : 0 ≤ Cm := by
    dsimp [Cm, fourProfilePowerLowerConstant]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (le_trans zero_le_one p.hm) hBrel)
        (Real.rpow_nonneg hM _)
    · exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (le_trans zero_le_one p.hm) (by linarith [p.hm]))
          (Real.rpow_nonneg hM _)) hDU
  have hV0 : 0 ≤ V := by
    dsimp [V]
    exact Real.rpow_nonneg hM _
  have hwsum0 : 0 ≤ wsum := by
    dsimp [wsum, fourProfilePerturbationSum]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hPm : |(P2 - P1) / h| ≤ Am * |q| + Cm * wsum := by
    simpa only [P2, P1, q, wsum, Am, Cm,
      fourProfilePerturbationQuotient, fourProfilePerturbationSum,
      fourProfilePowerLinearConstant, fourProfilePowerLowerConstant] using
      four_profile_power_quotient_bound_of_one_le
        p.hm hM hBrel hDU (ha2_mem x) (hb2_mem x)
        (ha1_mem x) (hb1_mem x) (hb2pos x) (hb1pos x)
        (hbase x) (hrelative x)
  have hPmRhs0 : 0 ≤ Am * |q| + Cm * wsum :=
    add_nonneg (mul_nonneg hAm0 (abs_nonneg _))
      (mul_nonneg hCm0 hwsum0)
  have hP1 : |P1| ≤ Am * |a1 x - b1 x| := by
    dsimp [P1, Am, fourProfilePowerLinearConstant]
    exact abs_rpow_sub_rpow_le_of_mem_Icc p.hm hM
      (ha1_mem x) (hb1_mem x)
  have hBpow : |(b2 x ^ p.m - b1 x ^ p.m) / h| ≤ Am * DU := by
    rw [abs_div]
    have hp := abs_rpow_sub_rpow_le_of_mem_Icc p.hm hM
      (hb2_mem x) (hb1_mem x)
    have habsh : 0 < |h| := abs_pos.mpr hh
    apply (div_le_iff₀ habsh).2
    calc
      |b2 x ^ p.m - b1 x ^ p.m| ≤
          fourProfilePowerLinearConstant p.m M * |b2 x - b1 x| := hp
      _ = fourProfilePowerLinearConstant p.m M *
          (|(b2 x - b1 x) / h| * |h|) := by
        rw [abs_div]
        field_simp
      _ ≤ fourProfilePowerLinearConstant p.m M * (DU * |h|) := by
        gcongr
        exact hbase x
      _ = (Am * DU) * |h| := by simp only [Am]; ring
  have hrb2 : |deriv (frozenElliptic p b2) x| ≤ V := by
    simpa only [V] using frozenElliptic_deriv_abs_le_rpow_of_Icc
      p hM hb2 hb2_mem x
  have hrbq : |(deriv (frozenElliptic p b2) x -
      deriv (frozenElliptic p b1) x) / h| ≤ 2 * V := by
    simpa only [V] using hbase_resolver x
  have hD2 : |D2| ≤ 2 * V := by
    dsimp [D2]
    calc
      |deriv (frozenElliptic p a2) x - deriv (frozenElliptic p b2) x| ≤
          |deriv (frozenElliptic p a2) x| +
            |deriv (frozenElliptic p b2) x| := abs_sub _ _
      _ ≤ V + V := by
        apply add_le_add
        · simpa only [V] using
            (frozenElliptic_deriv_abs_le_rpow_of_Icc
              p hM ha2 ha2_mem x)
        · exact hrb2
      _ = 2 * V := by ring
  have ha1pow : |a1 x ^ p.m| ≤ M ^ p.m := by
    rw [abs_of_nonneg (Real.rpow_nonneg (ha1_mem x).1 _)]
    exact Real.rpow_le_rpow (ha1_mem x).1 (ha1_mem x).2
      (le_trans zero_le_one p.hm)
  have hApowEq : (a2 x ^ p.m - a1 x ^ p.m) / h =
      (P2 - P1) / h + (b2 x ^ p.m - b1 x ^ p.m) / h := by
    dsimp [P2, P1]
    ring
  have hsplit : fourProfileFluxQuotient p h a2 b2 a1 b1 x =
      ((P2 - P1) / h) * deriv (frozenElliptic p b2) x +
      P1 * ((deriv (frozenElliptic p b2) x -
        deriv (frozenElliptic p b1) x) / h) +
      ((a2 x ^ p.m - a1 x ^ p.m) / h) * D2 +
      a1 x ^ p.m * G := by
    dsimp [fourProfileFluxQuotient, P2, P1, D2, G,
      fourProfileResolverGradient]
    ring
  rw [hsplit]
  have hfour :
      |((P2 - P1) / h) * deriv (frozenElliptic p b2) x +
        P1 * ((deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h) +
        ((a2 x ^ p.m - a1 x ^ p.m) / h) * D2 +
        a1 x ^ p.m * G| ≤
      |(P2 - P1) / h| * |deriv (frozenElliptic p b2) x| +
      |P1| * |(deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h| +
      |(a2 x ^ p.m - a1 x ^ p.m) / h| * |D2| +
      |a1 x ^ p.m| * |G| := by
    have h1 := abs_add_le
      (((P2 - P1) / h) * deriv (frozenElliptic p b2) x)
      (P1 * ((deriv (frozenElliptic p b2) x -
        deriv (frozenElliptic p b1) x) / h))
    have h2 := abs_add_le
      (((P2 - P1) / h) * deriv (frozenElliptic p b2) x +
        P1 * ((deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h))
      (((a2 x ^ p.m - a1 x ^ p.m) / h) * D2)
    have h3 := abs_add_le
      ((((P2 - P1) / h) * deriv (frozenElliptic p b2) x +
        P1 * ((deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h)) +
        ((a2 x ^ p.m - a1 x ^ p.m) / h) * D2)
      (a1 x ^ p.m * G)
    simp only [abs_mul] at h1 h2 h3 ⊢
    linarith
  calc
    |((P2 - P1) / h) * deriv (frozenElliptic p b2) x +
        P1 * ((deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h) +
        ((a2 x ^ p.m - a1 x ^ p.m) / h) * D2 +
        a1 x ^ p.m * G| ≤
      |(P2 - P1) / h| * |deriv (frozenElliptic p b2) x| +
      |P1| * |(deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h| +
      |(a2 x ^ p.m - a1 x ^ p.m) / h| * |D2| +
      |a1 x ^ p.m| * |G| := hfour
    _ = |(P2 - P1) / h| * |deriv (frozenElliptic p b2) x| +
      |P1| * |(deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h| +
      |((P2 - P1) / h + (b2 x ^ p.m - b1 x ^ p.m) / h)| * |D2| +
      |a1 x ^ p.m| * |G| := by
        rw [hApowEq]
    _ ≤ |(P2 - P1) / h| * |deriv (frozenElliptic p b2) x| +
      |P1| * |(deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h| +
      (|(P2 - P1) / h| * |D2| +
        |(b2 x ^ p.m - b1 x ^ p.m) / h| * |D2|) +
      |a1 x ^ p.m| * |G| := by
        gcongr
        calc
          |(P2 - P1) / h + (b2 x ^ p.m - b1 x ^ p.m) / h| * |D2| ≤
              (|(P2 - P1) / h| +
                |(b2 x ^ p.m - b1 x ^ p.m) / h|) * |D2| :=
            mul_le_mul_of_nonneg_right
              (abs_add_le ((P2 - P1) / h)
                ((b2 x ^ p.m - b1 x ^ p.m) / h)) (abs_nonneg _)
          _ = |(P2 - P1) / h| * |D2| +
              |(b2 x ^ p.m - b1 x ^ p.m) / h| * |D2| := by ring
    _ ≤ (Am * |q| + Cm * wsum) * V +
        (Am * |a1 x - b1 x|) * (2 * V) +
        ((Am * |q| + Cm * wsum) * (2 * V) +
          (Am * DU) * |D2|) +
        M ^ p.m * |G| := by
      have ht1 : |(P2 - P1) / h| *
          |deriv (frozenElliptic p b2) x| ≤
          (Am * |q| + Cm * wsum) * V :=
        mul_le_mul hPm hrb2 (abs_nonneg _) hPmRhs0
      have ht2 : |P1| * |(deriv (frozenElliptic p b2) x -
          deriv (frozenElliptic p b1) x) / h| ≤
          (Am * |a1 x - b1 x|) * (2 * V) :=
        mul_le_mul hP1 hrbq (abs_nonneg _)
          (mul_nonneg hAm0 (abs_nonneg _))
      have ht3a : |(P2 - P1) / h| * |D2| ≤
          (Am * |q| + Cm * wsum) * (2 * V) :=
        mul_le_mul hPm hD2 (abs_nonneg _) hPmRhs0
      have ht3b : |(b2 x ^ p.m - b1 x ^ p.m) / h| * |D2| ≤
          (Am * DU) * |D2| :=
        mul_le_mul_of_nonneg_right hBpow (abs_nonneg _)
      have ht4 : |a1 x ^ p.m| * |G| ≤ M ^ p.m * |G| :=
        mul_le_mul_of_nonneg_right ha1pow (abs_nonneg _)
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · exact ht1
          · exact ht2
        · apply add_le_add
          · exact ht3a
          · exact ht3b
      · exact ht4
    _ ≤ (3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) * |q| +
        (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
          2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) * wsum +
        (fourProfilePowerLinearConstant p.m M * DU) * |D2| +
        M ^ p.m * |G| := by
      have hw1 : |a1 x - b1 x| ≤ wsum := by
        dsimp [wsum, fourProfilePerturbationSum]
        exact le_add_of_nonneg_right (abs_nonneg _)
      have hcoef : 0 ≤ 2 * V * Am := by positivity
      have hmid : (Am * |a1 x - b1 x|) * (2 * V) ≤
          Am * wsum * (2 * V) := by
        gcongr
      calc
        (Am * |q| + Cm * wsum) * V +
              (Am * |a1 x - b1 x|) * (2 * V) +
            ((Am * |q| + Cm * wsum) * (2 * V) +
              Am * DU * |D2|) +
          M ^ p.m * |G| ≤
            (Am * |q| + Cm * wsum) * V +
              (Am * wsum) * (2 * V) +
            ((Am * |q| + Cm * wsum) * (2 * V) +
              Am * DU * |D2|) +
          M ^ p.m * |G| := by gcongr
        _ = _ := by
          dsimp [Am, Cm, V, q, wsum,
            fourProfilePowerLinearConstant, fourProfilePowerLowerConstant]
          ring
