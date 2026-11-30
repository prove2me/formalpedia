-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.stdHLat_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:45:55.97241+00:00
-- url     : https://prove2.me/submissions/17a0b6a6-8e42-4bbf-b27a-50dd6dd32107

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (n : ℕ) :
    (ProvRowSide.stdHLat K n (Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin n))))).Good := by
  refine ⟨ProvRowSide.stdHLat_frames _ _ _, Submodule.fg_span (Set.finite_range _), ?_⟩
  show Submodule.span K (Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin n))) : Set (Fin n → K)) = ⊤
  rw [Submodule.span_span_of_tower, Module.Basis.span_eq]
end GlobalTheory.Mem.DivInhab
