-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:25:56.446276+00:00
-- url     : https://prove2.me/submissions/daf3e17c-4ece-43b5-8f4c-ee29bc66a8b5

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.CurveIsOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace GroundTheory.Heights₂.Heights.CurveIsOrbit
theorem _root_.solution {R : Type*} [CommRing R] {W W' : Ideal R} [W.IsPrime]
    (hle : W ≤ W') {d : ℕ} (hW : ringKrullDim (R ⧸ W) = d) (hW' : ringKrullDim (R ⧸ W') = d) :
    W = W' := by
  by_contra hne
  obtain ⟨f, hfW', hfW⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hr : Ideal.Quotient.mk W f ∈ nonZeroDivisors (R ⧸ W) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  have hg : ∀ a ∈ Ideal.span {Ideal.Quotient.mk W f}, Ideal.Quotient.factor hle a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hfW', mul_zero]
  have h2 : ringKrullDim (R ⧸ W') ≤ ringKrullDim ((R ⧸ W) ⧸ Ideal.span {Ideal.Quotient.mk W f}) :=
    ringKrullDim_le_of_surjective _
      (Ideal.Quotient.lift_surjective_of_surjective _ hg (Ideal.Quotient.factor_surjective hle))
  have h3 := (add_le_add_left h2 1).trans h1
  rw [hW, hW'] at h3
  have h4 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((d : ℕ) : WithBot ℕ∞) := by exact_mod_cast h3
  have h5 : d + 1 ≤ d := by exact_mod_cast h4
  omega
end GroundTheory.Heights₂.Heights.CurveIsOrbit
