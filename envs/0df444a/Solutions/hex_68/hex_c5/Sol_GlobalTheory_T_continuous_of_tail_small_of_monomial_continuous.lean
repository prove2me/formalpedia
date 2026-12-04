-- Prove2me | solution 1 for GlobalTheory.T.continuous_of_tail_small_of_monomial_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:46.450224+00:00
-- url     : https://prove2.me/submissions/62efd41d-0537-4028-aff8-0ea5454c3292

import Mathlib
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfTail
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfTailStatement
import Theorems.hex_d4.hex_e2.Thm_GlobalTheory_WeakClosed_continuous_of_tail


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [TopologicalSpace O] {n : ℕ} {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] (Φ : LetA O n →+ M), (∀ U ∈ 𝓝 (0 : M), ∃ k : ℕ, ∀ r : LetA O n, Φ (letπ ^ k * r) ∈ U) → (∀ j : ℕ, Continuous fun c : ZMod n → O => Φ (fun i => PowerSeries.C (c i) * PowerSeries.X ^ j)) → Continuous Φ := by
  first | exact @GlobalTheory.WeakClosed.continuous_of_tail | exact GlobalTheory.WeakClosed.continuous_of_tail | (intros; apply GlobalTheory.WeakClosed.continuous_of_tail <;> assumption)
end _root_.GlobalTheory.T
