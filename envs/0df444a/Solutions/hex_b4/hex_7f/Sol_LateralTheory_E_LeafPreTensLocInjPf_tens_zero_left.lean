-- Prove2me | solution 1 for LateralTheory.E.LeafPreTensLocInjPf.tens_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:25.403539+00:00
-- url     : https://prove2.me/submissions/5c516c17-2248-4401-b335-83d73ce636ad

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_b1.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafPreTensLocInjPf
import Theorems.hex_0e.hex_e8.Thm_LateralTheory_E_LeafPreTensLocInjPf_sec_sgl_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPreTensLocInjPf
open LateralTheory.E.LeafTensMonoPf LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafPreTensLocInjPf
theorem _root_.solution (F : Shv R) {J : Cx R} {s t : ℤ} (hs : s ≠ 0) {U : Scheme.{0}}
    (z : Sec ((sgl F).X s) U ⊗[ULift.{1} R] Sec (J.X t) U) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b => rw [sec_sgl_zero F hs a, TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]
end LateralTheory.E.LeafPreTensLocInjPf
