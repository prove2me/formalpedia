-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.swapKG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:43:07.373871+00:00
-- url     : https://prove2.me/submissions/ad4b23c9-f9c8-4bfd-8b4a-f026ee5a25dc

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_71.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_AmpGrp
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
attribute [local instance] UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp._p2m_local_instance_febc6e5456_99
variable (κ : Measure K) [IsProbabilityMeasure κ] (ν : Measure G) [ν.IsHaarMeasure]
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
theorem _root_.solution {f : K → G → ℂ} (hf : Continuous (Function.uncurry f)) {C : Set G} (hC : IsCompact C)
    (h0 : ∀ k g, g ∉ C → f k g = 0) : ∫ k, ∫ g, f k g ∂ν ∂κ = ∫ g, ∫ k, f k g ∂κ ∂ν :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_univ.prod hC) fun p hp => h0 p.1 p.2 fun h => hp ⟨trivial, h⟩))
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
