-- Prove2me | solution 1 for GlobalTheory.TorusFourier.exists_eNeg_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:04.264157+00:00
-- url     : https://prove2.me/submissions/8f3a5765-61d4-45fd-8d06-3e726ba77b2e

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_TorusFourier_eNeg_eq_one_iff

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
theorem _root_.solution {χ : W →ₗ[ℝ] ℝ} (h : χ ≠ 0) : ∃ a, eNeg χ a ≠ 1 := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (LinearMap.ext hc)
  refine ⟨(2 * χ a)⁻¹ • a, fun h1 => ?_⟩
  obtain ⟨k, hk⟩ := (eNeg_eq_one_iff _ _).1 h1
  have h2 : (2 * k : ℝ) = 1 := by
    rw [← hk, map_smul, smul_eq_mul]; field_simp
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega
end GlobalTheory.TorusFourier
