-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.SmoothGrowth.htInf_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:45.836559+00:00
-- url     : https://prove2.me/submissions/27756e47-34f6-4b12-9c41-6f8c8e4cd17d

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
import Theorems.hex_78.hex_fa.Thm_GlobalTheory_JSW_htGL_mul_le
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_JSW_htGL_pos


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
theorem _root_.solution (g h : GL (Fin n) (Cinf E)) : htInf (g * h) ≤ htInf g * htInf h := by
  unfold htInf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun w _ => (htGL_pos _).le) fun w _ => ?_
  rw [map_mul]
  exact htGL_mul_le _ _
end GlobalTheory.JSW.MirCinf.SmoothGrowth
