-- Prove2me | solution 1 for GlobalTheory.SupConstSize.massLev_size
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:35:05.418188+00:00
-- url     : https://prove2.me/submissions/0f60b5fd-a658-4514-bf8f-e5f4f1484436

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_b8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSizeBoundsClassNumberVolume
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound
import Theorems.hex_04.hex_fd.Thm_GlobalTheory_SupConstSize_finrank_eq_two_fdeg
import Theorems.hex_60.hex_fe.Thm_GlobalTheory_SupConstSize_one_le_dE
import Theorems.hex_b3.hex_2f.Thm_GlobalTheory_log_classNumber_le_log_abs_discr_div
import Theorems.hex_6a.hex_4e.Thm_GlobalTheory_log_size_bounds_class_number_volume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SupConstSize
open Real
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (L : ℝ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) (hL : 1 ≤ L) (hfr : Real.log (fdeg E * r) ≤ L)
    (hlM : Real.log M ≤ 30 * L) (hdE : Real.log (dE E) ≤ 4 * fdeg E * L) :
    1 ≤ massLev E r M ∧ Real.log (massLev E r M) ≤ 80 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * L := by
  have hn := finrank_eq_two_fdeg E
  have hf1 : 1 ≤ fdeg E := by
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    omega
  have hfR : (1 : ℝ) ≤ fdeg E := by exact_mod_cast hf1
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd1 := one_le_dE E
  have hd0 : 0 < dE E := by linarith
  have hh : 1 ≤ classNumber E := classNumber_pos E
  have hhR : (1 : ℝ) ≤ classNumber E := by exact_mod_cast hh
  have hrd : rdE E = dE E ^ (1 / (2 * (fdeg E : ℝ))) := by
    unfold rdE; rw [hn]; push_cast; ring_nf
  have hrd1 : 1 ≤ rdE E := by
    rw [hrd]; exact Real.one_le_rpow hd1 (by positivity)
  have hlrd : Real.log (rdE E) = Real.log (dE E) / (2 * fdeg E) := by
    rw [hrd, Real.log_rpow hd0]; ring
  have hexp0 : 0 ≤ (fdeg E : ℝ) * ((r : ℝ) ^ 2 - 1) / 2 := by
    have : (1:ℝ) ≤ (r:ℝ)^2 := by nlinarith
    have : 0 ≤ (r:ℝ)^2 - 1 := by linarith
    positivity
  have hm : massLev E r M = 2 * ((classNumber E : ℝ) * (M : ℝ) ^ (2 * fdeg E)) * (M : ℝ) ^ (2 * fdeg E * r ^ 2) *
      rdE E ^ ((fdeg E : ℝ) * ((r : ℝ) ^ 2 - 1) / 2) := by
    unfold massLev GlobalTheory.UCls.massBd; push_cast; ring
  have hA : 1 ≤ (classNumber E : ℝ) * (M : ℝ) ^ (2 * fdeg E) := one_le_mul_of_one_le_of_one_le hhR (one_le_pow₀ hMR)
  have hB : 1 ≤ (M : ℝ) ^ (2 * fdeg E * r ^ 2) := one_le_pow₀ hMR
  have hC : 1 ≤ rdE E ^ ((fdeg E : ℝ) * ((r : ℝ) ^ 2 - 1) / 2) := Real.one_le_rpow hrd1 hexp0
  refine ⟨?_, ?_⟩
  · rw [hm]
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hC
    nlinarith
  · rw [hm, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow (by linarith), hlrd]
    have hlh := GlobalTheory.log_classNumber_le_log_abs_discr_div E (fdeg E) hn
    have hfr' : Real.log (fdeg E) + Real.log r ≤ L := by
      rw [← Real.log_mul (by positivity) (by positivity)]; exact hfr
    have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hMR
    have hlrd0 : 0 ≤ Real.log (dE E) / (2 * fdeg E) := div_nonneg (Real.log_nonneg hd1) (by positivity)
    have hlrd2 : Real.log (dE E) / (2 * fdeg E) ≤ 2 * L := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have key := (GlobalTheory.log_size_bounds_class_number_volume (fdeg E) r L (Real.log (dE E) / (2 * fdeg E)) (Real.log M)
      (Real.log (classNumber E)) 1 1 ((fdeg E : ℝ) * r * (r - 1) / 2) hfR hrR hL hfr' hlrd0 hlrd2 hlM0 hlM
      (by unfold dE at *; exact hlh) le_rfl (by simp [hlrd0]) one_pos rfl).2.2.1
    push_cast
    nlinarith [key]
