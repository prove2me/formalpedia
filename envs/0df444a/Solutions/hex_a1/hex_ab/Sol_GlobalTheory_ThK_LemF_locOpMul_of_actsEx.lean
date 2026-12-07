-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.locOpMul_of_actsEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:17.760409+00:00
-- url     : https://prove2.me/submissions/c04033be-baea-431b-84ab-12e742549ec3

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_3d.hex_4c.Thm_GlobalTheory_SmoothAtPlace_locOp_eq
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_ThK_acts_locOp_om
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThK.LemF
theorem _root_.solution (hA : ActsEx) : LocOpMul := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hPair v x y hx1 hx2 hy1 hy2 φ hφ
  have hy : Acts (evFin F v) (om y) φ (locOp v (om y) φ) := acts_locOp_om hA hPair hy1 hy2 hφ
  have hφ' := locOp_mem v (om y) φ
  have hx : Acts (evFin F v) (om x) (locOp v (om y) φ) (locOp v (om x) (locOp v (om y) φ)) :=
    acts_locOp_om hA hPair hx1 hx2 hφ'
  have hpres := (GlobalTheory.WeilM.IsUWeilPair.isUSplitting hPair.weil).pres
  refine locOp_eq hφ (locOp_mem v _ _) fun ρ hρ => ?_
  have hρ' : Rest (evFin F v) (locOp v (om y) φ) ρ := ⟨hρ.1, by rw [← hy ρ hρ]; exact hpres y _ hρ.2⟩
  rw [map_mul, Module.End.mul_apply, hy ρ hρ, hx ρ hρ']
end GlobalTheory.ThK.LemF
