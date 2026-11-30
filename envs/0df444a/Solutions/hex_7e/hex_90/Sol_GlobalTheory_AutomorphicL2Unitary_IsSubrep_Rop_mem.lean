-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.IsSubrep.Rop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:07.399677+00:00
-- url     : https://prove2.me/submissions/a534a4de-1f71-4a5c-b8b4-613cb0898f65

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_map_mem_of_isRepOp
import Theorems.hex_b3.hex_8e.Thm_GlobalTheory_AutomorphicL2Unitary_isRepOp_Rop
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace IsSubrep
theorem _root_.solution {W : Submodule ℂ (L2 Γ μ)} (hW : IsSubrep (R Γ μ) W) (hf : Integrable f μ) {F : L2 Γ μ}
    (hF : F ∈ W) : Rop Γ μ f F ∈ W := hW.map_mem_of_isRepOp (isRepOp_Rop hf) hF
end IsSubrep
end GlobalTheory.AutomorphicL2Unitary
