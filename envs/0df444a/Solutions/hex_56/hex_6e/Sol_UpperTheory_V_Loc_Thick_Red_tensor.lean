-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.Red.tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:12.53857+00:00
-- url     : https://prove2.me/submissions/ea6ebec5-a1eb-4577-96e7-c76a695cbcc2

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
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
variable [IsScalarTower Q B X] [IsScalarTower Q E X']
omit [IsScalarTower Q E B]
namespace UpperTheory.V.Loc.Thick
namespace Red
theorem _root_.solution (h : Red π p Λ) (P : Type) [AddCommGroup P] [Module Q P] :
    Red π (p.rTensor P) fun f => (Λ f).rTensor P where
  surj := LinearMap.rTensor_surjective P h.surj
  smul a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v b => simp only [smul_tmul', LinearMap.rTensor_tmul, h.smul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  ker x hx := by
    obtain ⟨y, rfl⟩ := (rTensor_exact P (LinearMap.exact_subtype_ker_map p) h.surj x).1 hx
    clear hx
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v b =>
      rw [LinearMap.rTensor_tmul]
      refine Submodule.smul_induction_on
        (p := fun w => w ⊗ₜ[Q] b ∈ (RingHom.ker π • ⊤ : Submodule B (X ⊗[Q] P)))
        (h.ker v v.2) (fun j hj w _ => ?_) fun a b ha hb => ?_
      · rw [← smul_tmul']; exact Submodule.smul_mem_smul hj trivial
      · rw [add_tmul]; exact Submodule.add_mem _ ha hb
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  form f j hf x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v b => simp only [smul_tmul', LinearMap.rTensor_tmul, h.form f j hf]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
end Red
end UpperTheory.V.Loc.Thick
