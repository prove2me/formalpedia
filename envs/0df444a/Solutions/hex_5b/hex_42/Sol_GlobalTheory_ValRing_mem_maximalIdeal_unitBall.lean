-- Prove2me | solution 1 for GlobalTheory.ValRing.mem_maximalIdeal_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:21:03.626455+00:00
-- url     : https://prove2.me/submissions/5cd8610a-1968-4362-84d1-1ccf9e400f90

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.ValRing
theorem _root_.solution (x : (unitBall : ValuationSubring K)) :
    x ∈ IsLocalRing.maximalIdeal (unitBall : ValuationSubring K) ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hx
    refine lt_of_le_of_ne x.2 fun h1 => hx ?_
    have hx0 : (x : K) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖(x : K)⁻¹‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    · show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
  · rintro hx ⟨u, hu⟩
    have h0 : ((u : (unitBall : ValuationSubring K)) : K) *
        (((u⁻¹ : (unitBall : ValuationSubring K)ˣ) : (unitBall : ValuationSubring K)) : K) = 1 :=
      congrArg Subtype.val u.mul_inv
    have h := congrArg norm h0
    rw [norm_mul, norm_one] at h
    have h2 : ‖((u⁻¹ : (unitBall : ValuationSubring K)ˣ) : K)‖ ≤ 1 := (u⁻¹ : (unitBall : ValuationSubring K)ˣ).1.2
    rw [hu] at h
    nlinarith [norm_nonneg ((u⁻¹ : (unitBall : ValuationSubring K)ˣ) : K), norm_nonneg (x : K)]
end GlobalTheory.ValRing
