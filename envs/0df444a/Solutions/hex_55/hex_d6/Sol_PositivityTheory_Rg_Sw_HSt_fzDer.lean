-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.fzDer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:15.057082+00:00
-- url     : https://prove2.me/submissions/d4d3e453-e645-4c18-91ff-04064ecf1b46

import Definitions.hex_fa.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ReConjMulLe
import Definitions.hex_27.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FzDer
import Theorems.hex_0e.hex_f4.Thm_PositivityTheory_Rg_Sw_AbsSt_iwa
import Theorems.hex_9d.hex_e0.Thm_PositivityTheory_Rg_Sw_AbsSt_kRCpt
import Theorems.hex_d7.hex_82.Thm_PositivityTheory_Rg_Sw_AbsSt_mR_mul
import Theorems.hex_3d.hex_e8.Thm_PositivityTheory_Rg_Sw_HSt_FL_cE_eq_exp
import Theorems.hex_3c.hex_5b.Thm_PositivityTheory_Rg_Sw_HSt_FL_continuous_rA
import Theorems.hex_d0.hex_8d.Thm_PositivityTheory_Rg_Sw_HSt_FL_continuous_rD
import Theorems.hex_29.hex_ca.Thm_PositivityTheory_Rg_Sw_HSt_FL_fz_deriv
import Theorems.hex_2f.hex_f7.Thm_PositivityTheory_Rg_Sw_HSt_FL_lie_dir
import Theorems.hex_54.hex_5a.Thm_PositivityTheory_Rg_Sw_HSt_FL_rA_up
import Theorems.hex_4d.hex_f7.Thm_PositivityTheory_Rg_Sw_HSt_FL_rD_up
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt.FL
open PositivityTheory.Rg.Sw.LVs.II (cE)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : FzDer := by
  intro n m e w Z b
  have hX : IsLie (if b = true then dir1 Z else dir2 Z) := lie_dir Z b
  haveI := kRCpt n
  have hc1 : Continuous fun k : KR n => rD (if b = true then dir1 Z else dir2 Z) (mR (k : GR n)) :=
    (continuous_rD _).comp continuous_subtype_val
  have hc2 : Continuous fun k : KR n => rA (if b = true then dir1 Z else dir2 Z) (mR (k : GR n)) :=
    (continuous_rA _).comp continuous_subtype_val
  obtain ⟨C1, hC1⟩ := (isCompact_range hc1).isBounded.exists_norm_le
  obtain ⟨C2, hC2⟩ := (isCompact_range hc2).isBounded.exists_norm_le
  refine ⟨|(e : ℝ)| * max C1 0 + ((m : ℝ) + 2 * ‖w‖) * max C2 0, by positivity, fun y => ?_⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := iwa n y
  obtain ⟨R, hR, hRb⟩ := fz_deriv (x := mR (p * k)) hX (p * k).2 m e w
  refine ⟨R, ?_, ?_⟩
  · simp only [cE_eq_exp]
    exact hR
  · refine hRb.trans ?_
    have e1 : rD (if b = true then dir1 Z else dir2 Z) (mR (p * k)) =
        rD (if b = true then dir1 Z else dir2 Z) (mR k) := by
      rw [mR_mul, rD_up]
    have e2 : rA (if b = true then dir1 Z else dir2 Z) (mR (p * k)) =
        rA (if b = true then dir1 Z else dir2 Z) (mR k) := by
      rw [mR_mul, rA_up _ _ _ hp]
    have b1 : ‖rD (if b = true then dir1 Z else dir2 Z) (mR k)‖ ≤ max C1 0 :=
      (hC1 _ ⟨⟨k, hk⟩, rfl⟩).trans (le_max_left _ _)
    have b2 : ‖rA (if b = true then dir1 Z else dir2 Z) (mR k)‖ ≤ max C2 0 :=
      (hC2 _ ⟨⟨k, hk⟩, rfl⟩).trans (le_max_left _ _)
    rw [e1, e2, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    gcongr
