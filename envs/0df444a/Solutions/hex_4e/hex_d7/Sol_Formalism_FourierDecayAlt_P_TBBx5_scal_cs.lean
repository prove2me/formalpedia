-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.scal_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:10.988088+00:00
-- url     : https://prove2.me/submissions/6bf0a094-df2d-4624-bea8-f7d7745e549d

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (α α₁ α₂ Pp q Q₁ Q₂ f₁ f₂ : ℝ) (hα : 0 ≤ α) (hαα : α ^ 2 = α₁ * α₂) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂)
    (hq : 0 < q) (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hP : 0 ≤ Pp) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (hcs : Pp ^ 2 * q ≤ f₁ * f₂) :
    α * Pp ≤ Real.sqrt (Q₁ * Q₂ / q) * Real.sqrt ((α₁ * f₁ / Q₁) * (α₂ * f₂ / Q₂)) := by
  have hQ₁' := hQ₁.ne'
  have hQ₂' := hQ₂.ne'
  have hq' := hq.ne'
  rw [← Real.sqrt_mul (div_nonneg (mul_pos hQ₁ hQ₂).le hq.le)]
  have heq : Q₁ * Q₂ / q * ((α₁ * f₁ / Q₁) * (α₂ * f₂ / Q₂)) = α ^ 2 * (f₁ * f₂) / q := by
    rw [hαα]
    field_simp
  rw [heq]
  refine (Real.le_sqrt (mul_nonneg hα hP) (div_nonneg (mul_nonneg (sq_nonneg α) (mul_nonneg hf₁ hf₂)) hq.le)).2 ?_
  rw [le_div_iff₀ hq]
  calc (α * Pp) ^ 2 * q = α ^ 2 * (Pp ^ 2 * q) := by ring
    _ ≤ α ^ 2 * (f₁ * f₂) := mul_le_mul_of_nonneg_left hcs (sq_nonneg α)
end Formalism.FourierDecayAlt.P.TBBx5
