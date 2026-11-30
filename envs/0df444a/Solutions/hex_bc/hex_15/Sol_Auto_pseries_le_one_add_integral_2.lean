-- Prove2me | solution 2 for Auto.pseries_le_one_add_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:58:51.931702+00:00
-- url     : https://prove2.me/submissions/41d27e82-505c-4751-998a-d72d40870344

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_70.hex_8c.Thm_Auto_rpow_interval_lower
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {p : ℝ} (hp : 1 < p) (J : ℕ) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
      1 + ∫ x in (1 : ℝ)..(J : ℝ), x ^ (-p) := by
  refine Nat.le_induction ?_ ?_ J hJ
  · norm_num
  · intro m hm hsum
    have hmR : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_num
    have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (m : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hm)]
      simp only [Set.mem_Icc, not_and_or]
      exact Or.inl (by norm_num)
    have hfirst : IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume (1 : ℝ) (m : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
    have hzero' : (0 : ℝ) ∉ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hle]
      simp only [Set.mem_Icc, not_and_or]
      exact Or.inl (not_le_of_gt hmR)
    have hsecond : IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr hzero')
    calc
      (∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ) ^ (-p)) =
          (∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-p)) +
            ((m + 1 : ℕ) : ℝ) ^ (-p) := by rw [Finset.sum_range_succ]
      _ ≤ (1 + ∫ x in (1 : ℝ)..(m : ℝ), x ^ (-p)) +
            ((m + 1 : ℕ) : ℝ) ^ (-p) := by gcongr
      _ ≤ 1 + ((∫ x in (1 : ℝ)..(m : ℝ), x ^ (-p)) +
            ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-p)) := by
        linarith [rpow_interval_lower hp m hm]
      _ = 1 + ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-p) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hfirst hsecond]
end Auto
