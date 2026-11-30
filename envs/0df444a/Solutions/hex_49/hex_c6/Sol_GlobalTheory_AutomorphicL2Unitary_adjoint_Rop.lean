-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.adjoint_Rop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:06.59523+00:00
-- url     : https://prove2.me/submissions/185f8f0b-1287-45b2-bc62-ec153a0b30ae

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_R
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_OpTrace_IsUnitaryRep_adjoint_repOp
import Theorems.hex_24.hex_47.Thm_GlobalTheory_SqIntRep_isInvInvariant_of_unimodular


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
variable [μ.IsMulRightInvariant]
variable [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
variable {f f' : G → ℂ}
namespace GlobalTheory.AutomorphicL2Unitary
theorem _root_.solution [μ.IsOpenPosMeasure] (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousLinearMap.adjoint (Rop Γ μ f) = Rop Γ μ (starFn f) := by
  have : μ.IsHaarMeasure := {}
  have := GlobalTheory.SqIntRep.isInvInvariant_of_unimodular μ
  exact (isUnitaryRep_R Γ μ).adjoint_repOp hf hc
end GlobalTheory.AutomorphicL2Unitary
