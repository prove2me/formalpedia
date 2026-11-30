-- Prove2me | solution 1 for UpperTheory.V.PiLin.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:37:02.784173+00:00
-- url     : https://prove2.me/submissions/d034b87c-bdb1-4871-8baf-05030d352352

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UpperTheory.V.PiLin
private theorem exists_equivariant_projection_onto_invariant_submodule {R V ι : Type*} [AddCommGroup V] [Module ℂ V] (T : R → V →ₗ[ℂ] V)
    (χ : ι → R → ℂ) (a : R → ℂ) (s : Finset ι) (v : ι → V)
    (hv : ∀ i ∈ s, ∀ t, T t (v i) = χ i t • v i) (ha : ∀ i ∈ s, χ i ≠ a)
    (hx : ∀ t, T t (∑ i ∈ s, v i) = a t • ∑ i ∈ s, v i) : ∑ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert b s hb ih =>
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha b (Finset.mem_insert_self b s))
    have hvs : ∀ i ∈ s, ∀ t, T t (v i) = χ i t • v i :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have key : (a t - χ b t) • ∑ i ∈ insert b s, v i = ∑ i ∈ s, (χ i t - χ b t) • v i := by
      rw [sub_smul, ← hx t, Finset.sum_insert hb, map_add, map_sum,
        Finset.sum_congr rfl (fun i hi => hvs i hi t), hv b (Finset.mem_insert_self b s) t]
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_add]
      abel
    have hz := ih (fun i => (χ i t - χ b t) • v i)
      (fun i hi t' => by rw [map_smul, hvs i hi t', smul_comm])
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun t' => by rw [← key, map_smul, hx t', smul_comm])
    rw [← key] at hz
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
end UpperTheory.V.PiLin
end

set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin
namespace UpperTheory.V.PiLin
theorem _root_.solution {R G V : Type} {J : Type 1} [AddCommGroup V] [Module ℂ V] (T : R → V →ₗ[ℂ] V) (π : G → V →ₗ[ℂ] V)
    (E : Submodule ℂ V) (hE : ∀ g, ∀ F ∈ E, π g F ∈ E) (hc : ∀ t g, ∀ F ∈ E, T t (π g F) = π g (T t F))
    (W : J → Submodule ℂ V) (χ : J → R → ℂ) (hW : ∀ j t, ∀ F ∈ W j, T t F = χ j t • F) (hsup : E = ⨆ j, W j)
    (F0 : V) (h0 : F0 ∈ E) (hne : F0 ≠ 0) :
    ∃ (j0 : J) (Y : Submodule ℂ V) (p : V →ₗ[ℂ] Y), W j0 ≠ ⊥ ∧ (∀ g, ∀ F ∈ Y, π g F ∈ Y) ∧ p F0 ≠ 0 ∧
      (∀ t, ∀ F ∈ E, p (T t F) = χ j0 t • p F) ∧ (∀ g, ∀ F ∈ E, (p (π g F) : V) = π g (p F)) ∧
      Y ≤ ⨆ j : {j // χ j = χ j0}, W j := by
  classical
  have hYe : ∀ c, ∀ x ∈ ⨆ j : {j // χ j = c}, W j, ∀ t, T t x = c t • x := by
    intro c x hx t
    refine Submodule.iSup_induction _ (motive := fun x => T t x = c t • x) hx ?_ ?_ ?_
    · intro j y hy
      rw [hW j.1 t y hy, j.2]
    · simp
    · intro y z hy hz
      rw [map_add, hy, hz, smul_add]
  have hKz : ∀ c, ∀ x ∈ ⨆ j : {j // χ j ≠ c}, W j, (∀ t, T t x = c t • x) → x = 0 := by
    intro c x hx hxe
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
    subst hμ
    exact exists_equivariant_projection_onto_invariant_submodule T (fun j : {j // χ j ≠ c} => χ j.1) c s (fun j => (μ j : V))
      (fun j _ t => hW j.1 t _ (μ j).2) (fun j _ => j.2) hxe
  have hsplit : ∀ c, E = (⨆ j : {j // χ j = c}, W j) ⊔ ⨆ j : {j // χ j ≠ c}, W j := by
    intro c
    rw [hsup, iSup_split W (fun j => χ j = c), iSup_subtype', iSup_subtype']
  have hTK : ∀ c t, ∀ x ∈ ⨆ j : {j // χ j ≠ c}, W j, T t x ∈ ⨆ j : {j // χ j ≠ c}, W j := by
    intro c t x hx
    refine Submodule.iSup_induction _ (motive := fun x => T t x ∈ ⨆ j : {j // χ j ≠ c}, W j) hx
      ?_ ?_ ?_
    · intro j y hy
      rw [hW j.1 t y hy]
      exact Submodule.mem_iSup_of_mem j (Submodule.smul_mem _ _ hy)
    · simp
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  have hEY : ∀ c, ∀ F ∈ E, (∀ t, T t F = c t • F) → F ∈ ⨆ j : {j // χ j = c}, W j := by
    intro c F hF hFe
    rw [hsplit c] at hF
    obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.mp hF
    have hke : ∀ t, T t k = c t • k := by
      intro t
      have h1 := hFe t
      rw [map_add, hYe c y hy t, smul_add] at h1
      exact add_left_cancel h1
    rw [hKz c k hk hke, add_zero]
    exact hy
  have hYE : ∀ c, (⨆ j : {j // χ j = c}, W j) ≤ E := by
    intro c
    rw [hsplit c]
    exact le_sup_left
  have hKE : ∀ c, (⨆ j : {j // χ j ≠ c}, W j) ≤ E := by
    intro c
    rw [hsplit c]
    exact le_sup_right
  have hπY : ∀ c g, ∀ F ∈ ⨆ j : {j // χ j = c}, W j, π g F ∈ ⨆ j : {j // χ j = c}, W j := by
    intro c g F hF
    refine hEY c _ (hE g F (hYE c hF)) fun t => ?_
    rw [hc t g F (hYE c hF), hYe c F hF t, map_smul]
  have hπK : ∀ c g, ∀ x ∈ ⨆ j : {j // χ j ≠ c}, W j, π g x ∈ ⨆ j : {j // χ j ≠ c}, W j := by
    intro c g x hx
    refine Submodule.iSup_induction _ (motive := fun x => π g x ∈ ⨆ j : {j // χ j ≠ c}, W j) hx
      ?_ ?_ ?_
    · intro j y hy
      have h1 : π g y ∈ ⨆ i : {i // χ i = χ j.1}, W i :=
        hπY (χ j.1) g y (Submodule.mem_iSup_of_mem (⟨j.1, rfl⟩ : {i // χ i = χ j.1}) hy)
      have hle : (⨆ i : {i // χ i = χ j.1}, W i) ≤ ⨆ j : {j // χ j ≠ c}, W j :=
        iSup_le fun i => le_iSup (fun j : {j // χ j ≠ c} => W j.1) ⟨i.1, by rw [i.2]; exact j.2⟩
      exact hle h1
    · simp
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  have h0' := h0
  rw [hsup] at h0'
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h0'
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  obtain ⟨j1, -, hu⟩ : ∃ j1 ∈ s, ∑ i ∈ s.filter (fun i => χ i = χ j1), (μ i : V) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    rw [← hμ, ← Finset.sum_fiberwise_of_maps_to (g := χ) (t := s.image χ)
      (fun i hi => Finset.mem_image_of_mem χ hi)]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact hcon j hj
  obtain ⟨j0, hj0, hμ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hχ : χ j0 = χ j1 := (Finset.mem_filter.mp hj0).2
  rw [← hχ] at hu
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl E
  have hYK : IsCompl (⨆ j : {j // χ j = χ j0}, W j) ((⨆ j : {j // χ j ≠ χ j0}, W j) ⊔ C) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxY hxKC
      obtain ⟨k, hk, c', hc', rfl⟩ := Submodule.mem_sup.mp hxKC
      have hc'E : c' ∈ E := by
        have h2 : c' = (k + c') - k := by abel
        rw [h2]
        exact Submodule.sub_mem _ (hYE _ hxY) (hKE _ hk)
      have hc'0 : c' = 0 := (Submodule.disjoint_def.mp hC.disjoint) c' hc'E hc'
      subst hc'0
      rw [add_zero] at hxY ⊢
      exact hKz (χ j0) k hk (hYe (χ j0) k hxY)
    · rw [codisjoint_iff, ← sup_assoc, ← hsplit (χ j0)]
      exact hC.sup_eq_top
  have hpY : ∀ y (hy : y ∈ ⨆ j : {j // χ j = χ j0}, W j),
      Submodule.projectionOnto _ _ hYK y = ⟨y, hy⟩ :=
    fun y hy => Submodule.projectionOnto_apply_of_mem_left hYK hy
  have hpK : ∀ k ∈ ⨆ j : {j // χ j ≠ χ j0}, W j, Submodule.projectionOnto _ _ hYK k = 0 :=
    fun k hk => Submodule.projectionOnto_apply_of_mem_right hYK (Submodule.mem_sup_left hk)
  refine ⟨j0, _, Submodule.projectionOnto _ _ hYK, ?_, hπY (χ j0), ?_, ?_, ?_, le_rfl⟩
  · intro hbot
    exact hμ0 ((Submodule.eq_bot_iff _).mp hbot _ (μ j0).2)
  · have huY : (∑ i ∈ s.filter (fun i => χ i = χ j0), (μ i : V)) ∈ ⨆ j : {j // χ j = χ j0}, W j :=
      Submodule.sum_mem _ fun i hi =>
        Submodule.mem_iSup_of_mem (⟨i, (Finset.mem_filter.mp hi).2⟩ : {j // χ j = χ j0}) (μ i).2
    have hrK : (∑ i ∈ s.filter (fun i => ¬ χ i = χ j0), (μ i : V)) ∈ ⨆ j : {j // χ j ≠ χ j0}, W j :=
      Submodule.sum_mem _ fun i hi =>
        Submodule.mem_iSup_of_mem (⟨i, (Finset.mem_filter.mp hi).2⟩ : {j // χ j ≠ χ j0}) (μ i).2
    intro hp
    apply hu
    rw [← hμ, ← Finset.sum_filter_add_sum_filter_not s (fun i => χ i = χ j0), map_add,
      hpK _ hrK, add_zero, hpY _ huY] at hp
    simpa using congrArg Subtype.val hp
  · intro t F hF
    rw [hsplit (χ j0)] at hF
    obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.mp hF
    simp only [map_add, map_smul, hYe _ y hy t, hpK _ hk, hpK _ (hTK _ t k hk), add_zero]
  · intro g F hF
    rw [hsplit (χ j0)] at hF
    obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.mp hF
    simp [hpK _ hk, hpK _ (hπK _ g k hk), hpY _ hy, hpY _ (hπY _ g y hy)]
end UpperTheory.V.PiLin
