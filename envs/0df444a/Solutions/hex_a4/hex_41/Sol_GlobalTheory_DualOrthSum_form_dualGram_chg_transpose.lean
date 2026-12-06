-- Prove2me | solution 1 for GlobalTheory.DualOrthSum.form_dualGram_chg_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:33.95461+00:00
-- url     : https://prove2.me/submissions/7e0b4604-6480-4805-ab29-4d7e3d2fcbe2

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open Matrix
open GlobalTheory GlobalTheory.DualOrthSum
open GlobalTheory.HermFrame
namespace GlobalTheory.DualOrthSum
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {N : Matrix n n ℂ}
    (hN : IsUnit N.det) (D : Matrix n n ℂ) (x y : n → ℂ) :
    form (dualGram (chg N D)) (Nᵀ *ᵥ x) (Nᵀ *ᵥ y) = form (dualGram D) x y := by
  have h := Matrix.mul_nonsing_inv N hN
  have h' : N⁻¹ᵀ * Nᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  rw [dualGram_chg h, form_chg, mulVec_mulVec, mulVec_mulVec, h', one_mulVec, one_mulVec]
end GlobalTheory.DualOrthSum
