-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.avg_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:49:07.956933+00:00
-- url     : https://prove2.me/submissions/4ea0e23c-12a4-4180-8e4d-d1fb27387ce8

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Theorems.hex_f8.hex_0c.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_int_cpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (U Kc : Subgroup G) [CompactSpace U] [CompactSpace Kc] (hU : U ≤ Kc) (lam : Measure U) [IsProbabilityMeasure lam]
    (κ : Measure Kc) [IsFiniteMeasure κ] [κ.IsMulLeftInvariant] (h : G → ℂ) (hc : Continuous h) :
    ∫ k : Kc, ∫ u : U, h ((u : G)⁻¹ * k) ∂lam ∂κ = ∫ k : Kc, h k ∂κ := by
  haveI : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  rw [integral_integral_swap (int_cpt _ (by fun_prop))]
  have : ∀ u : U, ∫ k : Kc, h ((u : G)⁻¹ * k) ∂κ = ∫ k : Kc, h k ∂κ := fun u =>
    integral_mul_left_eq_self (fun k : Kc => h k) (⟨u, hU u.2⟩⁻¹ : Kc)
  simp [this]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
