-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.BasisN.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:23:05.992841+00:00
-- url     : https://prove2.me/submissions/e93b2a4d-7d59-4ca4-83c9-c0399c208f84

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Theorems.hex_54.hex_76.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_sub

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
  {W : NData S ι pr D} {ℓ : ℕ} [Fact ℓ.Prime] {As AA WC : Type} [CommRing As] [CommRing AA] [CommRing WC]
  [Algebra ℤ_[ℓ] WC] {jS : As →+* (ι → A)} {jA : As →+* AA} {io : AA →+* WC} {φ : WC →+* WC}
  {Gg : Type} [Group Gg] {H : Subgroup Gg} {act : Gg →* (WC ≃+* WC)} {r : ℕ}
  {ρ : Gg → Matrix (Fin r) (Fin r) ℤ_[ℓ]}
namespace Formalism.RepresentationBoundsCohomology.JW
namespace BasisN
theorem _root_.solution {b : Fin r → ι → D} (hb : BasisN W jS b) {c c' : Fin r → As}
    (h : lc jS b c = lc jS b c') : c = c' := by
  have := hb.ind (c - c') (by
    have := lc_sub jS b c c'
    rw [h, sub_self] at this
    exact this)
  exact sub_eq_zero.mp this
end BasisN
end Formalism.RepresentationBoundsCohomology.JW
