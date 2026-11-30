-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulAs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:04.916887+00:00
-- url     : https://prove2.me/submissions/dd48d350-ecee-4e29-88ea-103c2caa87b0

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_20.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_smul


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
theorem _root_.solution {b : Fin r → ι → D} {z : ι → D} (a : As) (h : SpPhi W jS b z) :
    SpPhi W jS b (jS a • z) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨a • c, (lc_smul _ _ _ _).symm⟩
end SpPhi
end Formalism.RepresentationBoundsCohomology.JW
