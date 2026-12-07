-- Prove2me | solution 1 for GlobalTheory.T.breuilKisinPrismCoproduct_isPushout_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:51.828664+00:00
-- url     : https://prove2.me/submissions/bfad9c9b-866c-4f58-92ab-e26fa4a5d3e5

import Mathlib
import Definitions.hex_35.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductIsPushoutBaseChange
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ee.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductIsPushoutBaseChangeStatement
import Theorems.hex_c1.hex_51.Thm_GlobalTheory_BSP_env_isPO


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B B' : Obj l ↥(OL K)) (t p : B.A) (k : Hom B B') (En : Env bk B t p) (En' : Env bk B' (k.f t) (k.f p)), ∃ k' : Hom En.Q En'.Q, IsPO En.inl k k' En'.inl := by
  first | exact @GlobalTheory.BSP.env_isPO | exact GlobalTheory.BSP.env_isPO | (intros; apply GlobalTheory.BSP.env_isPO <;> assumption)
end _root_.GlobalTheory.T
