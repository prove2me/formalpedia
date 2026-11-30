-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.relIndex_le_of_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:54.36501+00:00
-- url     : https://prove2.me/submissions/f38650f5-f077-4474-9771-1b8189631bff

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
theorem _root_.solution {E' : Submodule (𝓞 K) V'} {E : Submodule (𝓞 K) V} (hE : E.FG)
    (α : V' →ₗ[K] V) (hαE : ∀ x ∈ E', α x ∈ E) {a m : ℕ} (v : Fin a → V') (hv : IsFrame K E' v)
    (w' : Fin m → V) (hu : IsFrame K E (Fin.append (fun i => α (v i)) w')) :
    (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E'.toAddSubgroup ≤
      (Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.relIndex
        E.toAddSubgroup := by
  classical
  have hA : ∀ x ∈ E', α x ∈ Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w')) →
      x ∈ Submodule.span (𝓞 K) (Set.range v) := by
    intro x hxE hxS
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hv.2.2 hxE)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).mp hxS
    have hli := Fintype.linearIndependent_iff.mp hu.2.1
    have key : ∀ k, algebraMap (𝓞 K) K (d k) = Fin.append c (fun _ : Fin m => (0 : K)) k := by
      intro k
      refine sub_eq_zero.mp (hli (fun k => algebraMap (𝓞 K) K (d k) -
        Fin.append c (fun _ : Fin m => (0 : K)) k) ?_ k)
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have h1 : ∑ k, algebraMap (𝓞 K) K (d k) • Fin.append (fun i => α (v i)) w' k = α x := by
        rw [← hd]
        exact Finset.sum_congr rfl fun k _ => algebraMap_smul K (d k) _
      rw [h1, ← hc, map_sum, Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, map_smul]
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi := key (Fin.castAdd m i)
    rw [Fin.append_left] at hi
    rw [← hi, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hB : ∀ x ∈ Submodule.span (𝓞 K) (Set.range v),
      α x ∈ Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w')) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨Fin.castAdd m i, by simp⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      rw [← algebraMap_smul K r y, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ r hy
  have hfin := IsFrame.relIndex_ne_zero hE hu
  have hmap : E'.toAddSubgroup.map α.toAddMonoidHom ≤ E.toAddSubgroup := by
    rintro _ ⟨x, hx, rfl⟩
    exact hαE x hx
  have hS'E : (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup ⊓ E'.toAddSubgroup =
      ((Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.comap
        α.toAddMonoidHom) ⊓ E'.toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      LinearMap.toAddMonoidHom_coe]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hB x h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hA x h2 h1, h2⟩
  calc (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E'.toAddSubgroup
      = ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup ⊓ E'.toAddSubgroup).relIndex
          E'.toAddSubgroup := (AddSubgroup.inf_relIndex_right _ _).symm
    _ = (((Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.comap
          α.toAddMonoidHom) ⊓ E'.toAddSubgroup).relIndex E'.toAddSubgroup := by rw [hS'E]
    _ = ((Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.comap
          α.toAddMonoidHom).relIndex E'.toAddSubgroup := AddSubgroup.inf_relIndex_right _ _
    _ = (Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.relIndex
          (E'.toAddSubgroup.map α.toAddMonoidHom) := AddSubgroup.relIndex_comap _ _ _
    _ ≤ _ := AddSubgroup.relIndex_le_of_le_right hmap hfin
end ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
