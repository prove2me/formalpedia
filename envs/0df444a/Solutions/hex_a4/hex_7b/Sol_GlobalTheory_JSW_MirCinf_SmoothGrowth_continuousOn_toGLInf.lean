-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.SmoothGrowth.continuousOn_toGLInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:57.980202+00:00
-- url     : https://prove2.me/submissions/8eef7236-2f0d-47a1-89b1-3651251f8bfb

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_isOpenEmbedding_valGLInf
import Theorems.hex_56.hex_87.Thm_GlobalTheory_JSW_MirCinf_val_toGLInf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.JSW.MirCinf.SmoothGrowth
namespace GlobalTheory.JSW.MirCinf.SmoothGrowth
theorem _root_.solution :
    ContinuousOn (fun x : Fin n → Fin n → Cinf E => toGLInf (Matrix.of x)) {x | IsUnit (Matrix.of x)} := by
  rw [isOpenEmbedding_valGLInf.isInducing.continuousOn_iff]
  exact continuousOn_id.congr fun x hx => val_toGLInf hx
end GlobalTheory.JSW.MirCinf.SmoothGrowth
