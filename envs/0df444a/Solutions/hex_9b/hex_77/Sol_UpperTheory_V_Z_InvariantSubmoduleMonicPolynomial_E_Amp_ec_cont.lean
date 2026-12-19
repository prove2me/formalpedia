-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.ec_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:50:36.791223+00:00
-- url     : https://prove2.me/submissions/b8299e98-5fbf-4e4c-b53a-ab1fbcc19b68

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_71.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_AmpGrp
import Theorems.hex_44.hex_66.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_contK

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
theorem _root_.solution {e : K → ℂ} (he : Continuous e) {β : G → ℂ} (hβ : Continuous β) : Continuous (ec κ e β) :=
  contK κ (f := fun g (k : K) => e k * β ((k : G)⁻¹ * g)) (by unfold Function.uncurry; fun_prop)
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
