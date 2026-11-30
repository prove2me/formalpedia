-- Prove2me | solution 1 for LateralTheory.E.LeafZModInjFlatPf.flat_of_injective_of_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:59:11.917152+00:00
-- url     : https://prove2.me/submissions/3c250f9e-1f9f-4a8f-aa12-4e40e55bf2a8

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_72.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafZModInjFlatPf
universe v
namespace LateralTheory.E.LeafZModInjFlatPf
theorem _root_.solution {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    (hP : ∀ a : R, ∃ b : R, b * a = 0 ∧ ∀ r : R, r * b = 0 → ∃ s : R, r = s * a)
    (M : Type v) [AddCommGroup M] [Module R M] (hM : Module.Injective R M) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
  intro I _
  obtain ⟨a, rfl⟩ : ∃ a : R, I = Ideal.span {a} :=
    ⟨_, (Ideal.span_singleton_generator I).symm⟩
  have ha : a ∈ Ideal.span ({a} : Set R) := Ideal.mem_span_singleton_self a
  have key : ∀ x : Ideal.span ({a} : Set R) ⊗[R] M, ∃ m : M, x = (⟨a, ha⟩ : Ideal.span ({a} : Set R)) ⊗ₜ m := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul i n =>
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 i.2
      refine ⟨s • n, ?_⟩
      rw [← smul_tmul]
      congr 1
      ext
      simp [smul_eq_mul, hs]
    | add x y hx hy =>
      obtain ⟨m1, rfl⟩ := hx
      obtain ⟨m2, rfl⟩ := hy
      exact ⟨m1 + m2, (tmul_add _ _ _).symm⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, rfl⟩ := key x
  simp at hx
  obtain ⟨b, hba, hb⟩ := hP a
  have well : ∀ r r' : R, r * b = r' * b → r • m = r' • m := by
    intro r r' h
    obtain ⟨s, hs⟩ := hb (r - r') (by rw [sub_mul, h, sub_self])
    rw [← sub_eq_zero, ← sub_smul, hs, mul_smul, hx, smul_zero]
  let f : Ideal.span ({b} : Set R) → R := fun x => Classical.choose (Ideal.mem_span_singleton'.1 x.2)
  have hf : ∀ x, f x * b = x := fun x => Classical.choose_spec (Ideal.mem_span_singleton'.1 x.2)
  let g : Ideal.span ({b} : Set R) →ₗ[R] M :=
    { toFun := fun x => f x • m
      map_add' := fun x y => by
        rw [← add_smul]; apply well; rw [hf, add_mul, hf, hf]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_smul]; apply well; rw [hf, mul_assoc, hf]; rfl }
  obtain ⟨g', hg'⟩ := Module.Baer.of_injective hM _ g
  have hm : m = b • g' 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, hg' b (Ideal.mem_span_singleton_self b)]
    show m = f _ • m
    conv_lhs => rw [← one_smul R m]
    apply well; rw [hf, one_mul]
  rw [hm, ← smul_tmul]
  have : b • (⟨a, ha⟩ : Ideal.span ({a} : Set R)) = 0 := by ext; simp [smul_eq_mul, hba]
  rw [this, zero_tmul]
end LateralTheory.E.LeafZModInjFlatPf
