-- Prove2me | solution 2 for GlobalTheory.T.integers_bounded_embeddings_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:58.825903+00:00
-- url     : https://prove2.me/submissions/8ec8c9b9-996e-488f-b72b-fbf303adadc2

import Mathlib
import Definitions.hex_1e.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCount
import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Theorems.hex_c9.hex_34.Thm_GlobalTheory_CompanionTheory_IntegerCount_card_bounded_conjugates_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    {β : 𝓞 E | ∀ τ : E →+* ℂ, ‖τ (β : E)‖ ≤ R}.Finite ∧
    (Set.ncard {β : 𝓞 E | ∀ τ : E →+* ℂ, ‖τ (β : E)‖ ≤ R} : ℝ) ≤ C * R ^ Module.finrank ℚ E := by
  first | exact @GlobalTheory.CompanionTheory.IntegerCount.card_bounded_conjugates_le | exact GlobalTheory.CompanionTheory.IntegerCount.card_bounded_conjugates_le | (intros; apply GlobalTheory.CompanionTheory.IntegerCount.card_bounded_conjugates_le <;> assumption)
end _root_.GlobalTheory.T
