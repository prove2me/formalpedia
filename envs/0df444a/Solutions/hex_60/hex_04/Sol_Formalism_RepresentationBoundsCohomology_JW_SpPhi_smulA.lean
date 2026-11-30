-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:12.194675+00:00
-- url     : https://prove2.me/submissions/9e34802d-c727-4cff-afc8-aea36a20ba8f

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_fe.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_sum
import Theorems.hex_7e.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulAs
import Theorems.hex_a7.hex_58.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.JW
namespace SpPhi
theorem _root_.solution (φs : As →+* As) (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    (hG : GenO O jS) {b : Fin r → ι → D} (hb : BasisN W jS b) {z : ι → D} (a : ι → A)
    (h : SpPhi W jS b z) : SpPhi W jS b (a • z) := by
  obtain ⟨n, c, o, rfl⟩ := hG a
  rw [Finset.sum_smul]
  refine SpPhi.sum _ _ fun k _ => ?_
  rw [mul_smul]
  exact SpPhi.smulAs _ (SpPhi.smulO φs hφs hb _ h)
end SpPhi
end Formalism.RepresentationBoundsCohomology.JW
