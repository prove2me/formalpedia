-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.det_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:30.544549+00:00
-- url     : https://prove2.me/submissions/7b2eb336-7f8a-4f06-a3d6-eb90ee67b7b6

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places
namespace GlobalTheory.OneBasis.Places
theorem _root_.solution {F : Type} [Field F] {r : ℕ} (B Em M : Matrix (Fin r) (Fin r) F) (p : Fin r → F) (hB : B.det ≠ 0)
    (hp : ∀ i, p i ≠ 0) :
    (Em * M).det = (∏ i, p i) * ((Matrix.of fun i j => Matrix.vecMul (Em i) B⁻¹ j / p j).det * (B * M).det) := by
  have e : (Matrix.of fun i j => Matrix.vecMul (Em i) B⁻¹ j / p j) * Matrix.diagonal p = Em * B⁻¹ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply, div_mul_cancel₀ _ (hp j)]
    rfl
  have e2 : Em * M = (Matrix.of fun i j => Matrix.vecMul (Em i) B⁻¹ j / p j) * Matrix.diagonal p * (B * M) := by
    rw [e, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (Ne.isUnit hB)]
  rw [e2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring
end GlobalTheory.OneBasis.Places
