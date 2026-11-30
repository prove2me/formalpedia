-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.IsSubrep.isSubrep_rep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:20:38.31555+00:00
-- url     : https://prove2.me/submissions/0875b6a7-a0cf-468c-8ac7-721fdf5640af

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
namespace GlobalTheory.AutomorphicL2Unitary
namespace IsSubrep
theorem _root_.solution (hW : IsSubrep π W) {T : Submodule ℂ W} :
    IsSubrep hW.rep T ↔ IsSubrep π (T.map W.subtype) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hW.1.isClosedEmbedding_subtypeVal.isClosedMap _ h1, ?_⟩
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, h2 g v hv, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun g v hv => ?_⟩
    · rw [← Submodule.comap_map_eq_of_injective W.injective_subtype T]
      exact h1.preimage continuous_subtype_val
    · obtain ⟨w, hw, e⟩ := h2 g v ⟨v, hv, rfl⟩
      rwa [← show w = hW.rep g v from Subtype.ext e]
end IsSubrep
end GlobalTheory.AutomorphicL2Unitary
