-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.div_mul_prod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:56:55.077483+00:00
-- url     : https://prove2.me/submissions/63a76e55-1cb1-444c-b85c-09864c2606af

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {I K : Type} {t : I → Ω} {u : K → Ω} {i : I} {k : K} {z : M.Z} :
    M.Div (fun q : I × K => t q.1 * u q.2) (i, k) z ↔ M.Div t i z ∧ M.Div u k z := by
  constructor
  · rintro ⟨h0, h⟩
    have hi : t i ≠ 0 := left_ne_zero_of_mul h0
    have hk : u k ≠ 0 := right_ne_zero_of_mul h0
    exact ⟨⟨hi, fun i' => by simpa [mul_div_mul_right _ _ hk] using h (i', k)⟩,
      ⟨hk, fun k' => by simpa [mul_div_mul_left _ _ hi] using h (i, k')⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_ne_zero h1.1 h2.1, fun q => by simpa [mul_div_mul_comm] using mul_mem (h1.2 q.1) (h2.2 q.2)⟩
end GlobalTheory.ZH.RatModel
