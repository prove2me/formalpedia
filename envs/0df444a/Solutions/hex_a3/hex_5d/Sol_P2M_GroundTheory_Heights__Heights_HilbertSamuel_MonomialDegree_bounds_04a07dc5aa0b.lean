-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:51.566664+00:00
-- url     : https://prove2.me/submissions/6ca0efd0-85fe-4ed7-a452-22ea83838be5

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_a6.hex_e2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_nonneg
import Theorems.hex_72.hex_a4.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_succ_sub_nonneg
import Theorems.hex_b9.hex_5d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_chiP_le
import Theorems.hex_13.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_chiP_succ_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution (D : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 0 ≤ chiP D n ∧ chiP D n ≤ C * (n : ℝ) ^ (D + 1) ∧
    0 ≤ chiP D (n + 1) - chiP D n ∧
      (1 ≤ n → chiP D (n + 1) - chiP D n ≤ C * (n : ℝ) ^ D * Real.log (n + 1)) := by
  obtain ⟨C₁, h₁⟩ := exists_chiP_le D
  obtain ⟨C₂, h₂⟩ := exists_chiP_succ_sub_le D
  refine ⟨max C₁ C₂, fun n => ⟨chiP_nonneg D n, (h₁ n).trans ?_, chiP_succ_sub_nonneg D n,
    fun hn => (h₂ n hn).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hl
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
