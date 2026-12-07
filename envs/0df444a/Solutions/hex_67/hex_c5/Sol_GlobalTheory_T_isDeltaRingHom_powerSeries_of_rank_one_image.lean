-- Prove2me | solution 1 for GlobalTheory.T.isDeltaRingHom_powerSeries_of_rank_one_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:42.429071+00:00
-- url     : https://prove2.me/submissions/1ed060e2-4f03-4e12-ae87-bba658999258

import Mathlib
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImage
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_c3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImageStatement
import Theorems.hex_02.hex_0e.Thm_GlobalTheory_sdelta_of_rank_one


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (C : Type) [CommRing C] (DC : Delta l C) (J : Ideal C), (l : C) ∈ J → IsHausdorff J C → ∀ (σ : (Wq l a)⟦X⟧ →+* C) (e : ℕ), σ X ^ e ∈ J → DC.δ (σ X) = 0 → IsδMap (deltaS l a) DC σ := by
  first | exact @GlobalTheory.sdelta_of_rank_one | exact GlobalTheory.sdelta_of_rank_one | (intros; apply GlobalTheory.sdelta_of_rank_one <;> assumption)
end _root_.GlobalTheory.T
