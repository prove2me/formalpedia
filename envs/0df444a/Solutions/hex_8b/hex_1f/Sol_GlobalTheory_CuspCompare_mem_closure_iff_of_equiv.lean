-- Prove2me | solution 1 for GlobalTheory.CuspCompare.mem_closure_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:40:33.416437+00:00
-- url     : https://prove2.me/submissions/33187e5d-9a45-4725-9c79-9f9028c659d1

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
open Formalism.MainNotions.S Formalism.UG NumberField
open scoped TensorProduct
namespace GlobalTheory.CuspCompare
theorem _root_.solution {G G' : Type} [Group G] [Group G'] (T : G' ≃* G) {A : Set G}
    (hA : ∃ N : Subgroup G, (N : Set G) = A) {S : Set G'} (hS : ∀ g, g ∈ S ↔ T g ∈ A) (h : G') :
    h ∈ Subgroup.closure S ↔ T h ∈ A := by
  obtain ⟨N, rfl⟩ := hA
  have e : S = (N.comap T.toMonoidHom : Set G') := Set.ext hS
  rw [e, Subgroup.closure_eq]
  exact Iff.rfl
end GlobalTheory.CuspCompare
