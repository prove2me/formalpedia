-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.MemL2Quotient.toL2_eq_iff_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:28.873936+00:00
-- url     : https://prove2.me/submissions/9e242b0a-68c2-4a86-9688-c5545fdad08c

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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
variable {Γ μ} {𝓕 : Set G} {φ ψ : G → ℂ}
variable [μ.IsMulLeftInvariant]
namespace GlobalTheory.AutomorphicL2Unitary
namespace MemL2Quotient
theorem _root_.solution (h : MemL2Quotient Γ μ φ) (h' : MemL2Quotient Γ μ ψ) : h.toL2 = h'.toL2 ↔ φ =ᵐ[μ] ψ :=
  l2DiscreteQuotient_ext_iff_lift_ae_eq.trans ⟨fun e => h.lift_toL2_ae_eq.symm.trans (e.trans h'.lift_toL2_ae_eq),
    fun e => h.lift_toL2_ae_eq.trans (e.trans h'.lift_toL2_ae_eq.symm)⟩
end MemL2Quotient
end GlobalTheory.AutomorphicL2Unitary
