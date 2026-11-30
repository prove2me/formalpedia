-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_inv_pow_mul_71583afe2813
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:15.393056+00:00
-- url     : https://prove2.me/submissions/5650d1e2-aa62-45d6-bfbe-e24e1046b57d

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
theorem _root_.solution (x c s : ℝ) (n i : ℕ) (hx : x ≠ 0) (hi : i ≤ n) :
    (x ^ n)⁻¹ * (c * 1 ^ i * x ^ (n - i) * s) = c * (1 / x) ^ i * 1 ^ (n - i) * s := by
  rw [pow_sub₀ _ hx hi, one_div, inv_pow, one_pow, one_pow,
    show (x ^ n)⁻¹ * (c * 1 * (x ^ n * (x ^ i)⁻¹) * s) = ((x ^ n)⁻¹ * x ^ n) * (c * (x ^ i)⁻¹ * s) by ring,
    inv_mul_cancel₀ (pow_ne_zero n hx)]
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
