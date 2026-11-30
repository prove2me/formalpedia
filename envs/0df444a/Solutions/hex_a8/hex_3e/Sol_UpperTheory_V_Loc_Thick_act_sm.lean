-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.act_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:14.274999+00:00
-- url     : https://prove2.me/submissions/46673a34-ed0e-426e-bbc0-a686eba9d6a3

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (g : V →ₗ[A] V) (u : P →ₗ[Q] P) (hu : ∀ (k : F) b, u (k • b) = k • u b) (c : A ⊗[Q] F)
    (y : V ⊗[Q] P) :
    AlgebraTensorModule.map g u (sm V P c y) = sm V P c (AlgebraTensorModule.map g u y) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a k =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v b => simp only [sm_tmul, AlgebraTensorModule.map_tmul, map_smul, hu]
end UpperTheory.V.Loc.Thick
