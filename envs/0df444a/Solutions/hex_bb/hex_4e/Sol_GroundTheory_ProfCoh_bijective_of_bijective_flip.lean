-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_of_bijective_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:48.80007+00:00
-- url     : https://prove2.me/submissions/82554d68-6d12-411f-83de-76281d5b77cd

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Theorems.hex_32.hex_cc.Thm_GroundTheory_ProfCoh_zmod_exists_apply_ne_zero
import Theorems.hex_9b.hex_d2.Thm_GroundTheory_ProfCoh_card_addMonoidHom_zmod_le
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Function
variable {n : ℕ}
variable [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite X] (hX : ∀ x : X, n • x = 0) (β : X →+ Y →+ Z) (t : Z →+ ZMod n)
    (h : Bijective fun y : Y => t.comp (β.flip y)) : Bijective fun x : X => t.comp (β x) := by
  let ψ : Y →+ (X →+ ZMod n) :=
    { toFun := fun y => t.comp (β.flip y)
      map_zero' := by ext; simp
      map_add' := fun y y' => by ext; simp }
  let φ : X →+ (Y →+ ZMod n) :=
    { toFun := fun x => t.comp (β x)
      map_zero' := by ext; simp
      map_add' := fun x x' => by ext; simp }
  let e : Y ≃+ (X →+ ZMod n) := AddEquiv.ofBijective ψ h
  let e' : (Y →+ ZMod n) ≃ ((X →+ ZMod n) →+ ZMod n) :=
    { toFun := fun f => f.comp e.symm.toAddMonoidHom
      invFun := fun g => g.comp e.toAddMonoidHom
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }
  have : Finite (Y →+ ZMod n) := Finite.of_equiv _ e'.symm
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero hX hne
    obtain ⟨y, hy⟩ := h.2 χ
    apply hχ
    rw [← hy]
    exact DFunLike.congr_fun hx y
  refine hinj.bijective_of_nat_card_le ?_
  calc Nat.card (Y →+ ZMod n) = Nat.card ((X →+ ZMod n) →+ ZMod n) := Nat.card_congr e'
    _ ≤ Nat.card (X →+ ZMod n) := card_addMonoidHom_zmod_le
    _ ≤ Nat.card X := card_addMonoidHom_zmod_le
end GroundTheory.ProfCoh
