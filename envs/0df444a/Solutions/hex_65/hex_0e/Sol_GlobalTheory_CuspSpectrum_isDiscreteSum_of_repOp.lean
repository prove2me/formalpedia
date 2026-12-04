-- Prove2me | solution 1 for GlobalTheory.CuspSpectrum.isDiscreteSum_of_repOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:45:51.366512+00:00
-- url     : https://prove2.me/submissions/ddd30c65-b2d3-4f6a-9a01-a9190cb34b90

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Theorems.hex_b5.hex_79.Thm_GlobalTheory_DiscreteSum_EnoughCompact_isDiscreteSum
import Theorems.hex_2e.hex_3c.Thm_GlobalTheory_OpTrace_IsUnitaryRep_comp_repOp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil
open scoped Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.CuspSpectrum
namespace GlobalTheory.CuspSpectrum
theorem _root_.solution {G K : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ρ : G →* (K →L[ℂ] K)} (hρ : IsUnitaryRep ρ)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : ∀ v ≠ 0, ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      IsCompactOperator (repOp ρ μ f) ∧ repOp ρ μ f v ≠ 0) : IsDiscreteSum ρ :=
  EnoughCompact.isDiscreteSum hρ fun v hv =>
    let ⟨_, h1, h2, h3, h4⟩ := h v hv
    ⟨_, h3, fun S hS x => (DFunLike.congr_fun (hρ.comp_repOp hρ h1 h2 S hS.2) x).symm, h4⟩
end GlobalTheory.CuspSpectrum
