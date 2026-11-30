-- Prove2me | solution 1 for GlobalTheory.LeastVar.truncatedLeastLatticeSize_rightTranslate_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:03:31.515795+00:00
-- url     : https://prove2.me/submissions/4d182487-0b5c-4504-b73a-a20f2be3a080

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Theorems.hex_53.hex_19.Thm_GlobalTheory_LeastVar_least_var
import Theorems.hex_28.hex_74.Thm_GlobalTheory_LeastVar_dOp_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar
namespace GlobalTheory.LeastVar
theorem _root_.solution (I : AutInst) (hn : 1 ≤ I.n) (x k : I.GA) (hk : k.2 ∈ I.Kset) :
    tau1 I x * Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) ≤ tau1 I (x * k) := by
  have h := least_var I hn x k hk
  have hD : 0 ≤ (∑ v, dOp (uMat (k.1 v))) / (I.f : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun v _ => dOp_nonneg hn (k.1 v)) (Nat.cast_nonneg _)
  have he : Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have he0 : 0 < Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) := Real.exp_pos _
  have e1 : tau1 I x = min (1 / 2) (least I x) := rfl
  have e2 : tau1 I (x * k) = min (1 / 2) (least I (x * k)) := rfl
  rw [e1, e2]
  refine le_min ?_ ?_
  · have h3 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (least I x)) he0.le
    linarith
  · exact (mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (least I x)) he0.le).trans h
end GlobalTheory.LeastVar
