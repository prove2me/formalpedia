-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.isSubrep_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:25:15.852111+00:00
-- url     : https://prove2.me/submissions/74a82a94-fcd8-4a3f-8f47-c093385c84f7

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
theorem _root_.solution : IsSubrep π ⊤ := ⟨isClosed_univ, fun _ _ _ => trivial⟩
end GlobalTheory.AutomorphicL2Unitary
