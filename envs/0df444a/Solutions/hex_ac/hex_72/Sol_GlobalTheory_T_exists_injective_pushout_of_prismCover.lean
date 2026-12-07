-- Prove2me | solution 1 for GlobalTheory.T.exists_injective_pushout_of_prismCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:06.965435+00:00
-- url     : https://prove2.me/submissions/47a281d3-278b-4c41-8424-db06edbd06a0

import Mathlib
import Definitions.hex_8a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectivePushoutOfPrismCover
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectivePushoutOfPrismCoverStatement
import Theorems.hex_11.hex_ba.Thm_GlobalTheory_BSP_cover_po_injective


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d) (B C : Obj l ↥(OL K)) (h : Hom B C), Cover h → ∀ (Q : Obj l ↥(OL K)) (a : Hom B Q), ∃ (Q' : Obj l ↥(OL K)) (h' : Hom Q Q') (a' : Hom C Q'), a'.comp h = h'.comp a ∧ Function.Injective h'.f := by
  first | exact @GlobalTheory.BSP.cover_po_injective | exact GlobalTheory.BSP.cover_po_injective | (intros; apply GlobalTheory.BSP.cover_po_injective <;> assumption)
end _root_.GlobalTheory.T
