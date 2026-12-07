-- Prove2me | solution 1 for GlobalTheory.T.breuilKisinHom_image_X_delta_zero_lifts_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:29:01.296675+00:00
-- url     : https://prove2.me/submissions/62a09c2d-b168-4bb0-8d94-542fc8aa7133

import Mathlib
import Definitions.hex_c0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomImageXDeltaZeroLiftsUniformizer
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_07.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomImageXDeltaZeroLiftsUniformizerStatement
import Theorems.hex_3e.hex_db.Thm_P2M_GlobalTheory_BSP_hf_X___and_str_4b15f98d8422


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Obj l ↥(OL K)) (g : Hom bk.prism C), C.D.δ (BK.hf g X) = 0 ∧ Ideal.Quotient.mk C.I (BK.hf g X) = C.str (bk.str.symm (Ideal.Quotient.mk _ X)) := by
  first | exact @GlobalTheory.BSP.hf_X_δ_and_str | exact GlobalTheory.BSP.hf_X_δ_and_str | (intros; apply GlobalTheory.BSP.hf_X_δ_and_str <;> assumption)
end _root_.GlobalTheory.T
