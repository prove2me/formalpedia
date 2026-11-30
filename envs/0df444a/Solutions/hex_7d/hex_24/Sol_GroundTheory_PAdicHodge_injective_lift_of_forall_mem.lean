-- Prove2me | solution 1 for GroundTheory.PAdicHodge.injective_lift_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:51.582526+00:00
-- url     : https://prove2.me/submissions/193c1b1b-2517-40e5-b383-465497385cda

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Theorems.hex_12.hex_3a.Thm_GroundTheory_PAdicHodge_injective_lift_of_linearDisjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial TensorProduct
variable {K₀ C E : Type*} [Field K₀] [Field C] [Field E] [Algebra K₀ C] [Algebra K₀ E]
  (j : C →ₐ[K₀] E) (F : IntermediateField K₀ E) (M N : IntermediateField K₀ C)
  (L : Type*) [Field L] [Algebra K₀ L] [Algebra L C] [IsScalarTower K₀ L C]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    (hM : ∀ y : C, j y ∈ F → y ∈ M)
    (hN : ∀ x : L, ((minpoly K₀ x).map (algebraMap K₀ N)).Splits)
    (hdisj : (M ⊓ N).LinearDisjoint L) {B : Type*} [CommRing B] [Algebra K₀ B] (g : B →ₐ[K₀] E)
    (hg : Function.Injective g) (hgF : ∀ b, g b ∈ F) :
    Function.Injective (Algebra.TensorProduct.lift (j.comp (IsScalarTower.toAlgHom K₀ L C)) g
      fun _ _ => Commute.all _ _) := by
  let g' : B →ₐ[K₀] F :=
    { toFun := fun b => ⟨g b, hgF b⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a b)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g a b)
      commutes' := fun r => Subtype.ext (g.commutes r) }
  have hg' : Function.Injective g' := fun a b h => hg (congrArg Subtype.val h)
  have hflat : Function.Injective (g'.toLinearMap.lTensor L) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hg'
  have heq : ∀ z, Algebra.TensorProduct.lift (j.comp (IsScalarTower.toAlgHom K₀ L C)) F.val
      (fun _ _ => Commute.all _ _) (g'.toLinearMap.lTensor L z) =
      Algebra.TensorProduct.lift (j.comp (IsScalarTower.toAlgHom K₀ L C)) g
      (fun _ _ => Commute.all _ _) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [g']
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z₁ z₂ h
  apply hflat
  apply injective_lift_of_linearDisjoint j F M N L hM hN hdisj
  rw [heq, heq, h]
end GroundTheory.PAdicHodge
