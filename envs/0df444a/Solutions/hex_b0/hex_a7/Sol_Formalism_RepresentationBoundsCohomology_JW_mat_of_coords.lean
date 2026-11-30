-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.mat_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:33:24.024589+00:00
-- url     : https://prove2.me/submissions/6c728313-8495-4a8f-8fce-c82f8ca4832b

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Theorems.hex_74.hex_7a.Thm_Formalism_RepresentationBoundsCohomology_JW_cmp_lc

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
theorem _root_.solution (C : Cmp W jS jA io φ H act ρ) (b y : Fin r → ι → D)
    (Mx : Matrix (Fin r) (Fin r) As) (h : ∀ k, y k = lc jS b (Mx k)) :
    (Matrix.of fun k j => C.cmp (y k) j) = (Mx.map jA).map io * xMat C b := by
  ext k j
  rw [Matrix.of_apply, h, cmp_lc, Matrix.mul_apply_eq_vecMul]
  rfl
end Formalism.RepresentationBoundsCohomology.JW
