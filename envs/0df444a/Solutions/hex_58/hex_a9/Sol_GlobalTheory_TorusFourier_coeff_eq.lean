-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:18:34.489048+00:00
-- url     : https://prove2.me/submissions/54962a92-19b6-490b-898e-b12426fd4251

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]
namespace GlobalTheory.TorusFourier
theorem _root_.solution [MeasurableSpace W] (μ : Measure W) (D : Set W) (f : W → ℂ) (χ : W →ₗ[ℝ] ℝ) :
    coeff μ D f χ =
      ((μ.real D : ℂ))⁻¹ * ∫ b in D, f b * cexp (-(2 * Real.pi * I) * (χ b : ℂ)) ∂μ := by
  rw [coeff, setAverage_eq, Complex.real_smul]; push_cast; rfl
end GlobalTheory.TorusFourier
