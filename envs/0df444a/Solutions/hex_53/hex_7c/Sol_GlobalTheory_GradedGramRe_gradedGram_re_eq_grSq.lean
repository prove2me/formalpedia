-- Prove2me | solution 1 for GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:52.690477+00:00
-- url     : https://prove2.me/submissions/a36ff29c-7e2c-4605-95bf-cd5ef95ca2f2

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_HermFrame_det_firstGram_succ
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory GlobalTheory.GradedGramRe
namespace GlobalTheory.GradedGramRe
theorem _root_.solution : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef → ∀ i : Fin n,
    (GlobalTheory.HermFrame.gradedGram M i () ()).re = GlobalTheory.GradedNorm.grSq M i := by
  intro n M hM i
  have h0 : 0 < ReciprocityTheory.ChartRestriction.G.FD.lminor M i.castSucc := GlobalTheory.GradedNorm.lminor_pos hM _
  have h1 : ReciprocityTheory.ChartRestriction.G.FD.lminor M i.castSucc = (GlobalTheory.HermFrame.firstGram i.2.le M).det := rfl
  have h2 : ReciprocityTheory.ChartRestriction.G.FD.lminor M i.succ = (GlobalTheory.HermFrame.firstGram (k := i + 1) i.2 M).det := rfl
  have hu : IsUnit (GlobalTheory.HermFrame.firstGram i.2.le M).det := by
    rw [← h1]; exact (ne_of_gt h0).isUnit
  have h := GlobalTheory.HermFrame.det_firstGram_succ M i hu
  rw [GlobalTheory.GradedNorm.grSq, h2, h, ← h1, mul_div_cancel_left₀ _ (ne_of_gt h0)]
end GlobalTheory.GradedGramRe
