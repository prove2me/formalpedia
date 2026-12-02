-- Prove2me | solution 1 for GlobalTheory.T.lengthModulo_span_le_of_forall_finset
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:27:49.121574+00:00
-- url     : https://prove2.me/submissions/67f52a8b-f745-40a1-bacf-1bdb817c877d

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Formalism.MainNotions

private theorem lenMod_eq_height_map {O M : Type} [CommRing O] [AddCommGroup M]
    [Module O M] (S H : Submodule O M) :
    BlochKatoDuality.lenMod S H = Order.height (S.map H.mkQ) := by
  let f := H.mkQ.comp (S ⊔ H).subtype
  have hk : LinearMap.ker f = H.comap (S ⊔ H).subtype := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = S.map H.mkQ := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup,
      Submodule.mkQ_map_self, sup_bot_eq]
  unfold BlochKatoDuality.lenMod
  rw [← hk, f.quotKerEquivRange.length_eq, Module.length_submodule, hr]

private theorem height_map_span_le {O M N : Type} [CommRing O] [AddCommGroup M]
    [AddCommGroup N] [Module O M] [Module O N] (f : M →ₗ[O] N)
    (S : Set M) (b : ℕ∞)
    (h : ∀ F : Finset M, (↑F : Set M) ⊆ S →
      Order.height ((Submodule.span O (↑F : Set M)).map f) ≤ b) :
    Order.height ((Submodule.span O S).map f) ≤ b := by
  classical
  by_cases hb : b = ⊤
  · simp [hb]
  let T := {F : Finset M // (↑F : Set M) ⊆ S}
  haveI : Nonempty T := ⟨⟨∅, by simp⟩⟩
  let P (F : T) := (Submodule.span O (↑F.val : Set M)).map f
  have hsup : (⨆ F : T, Order.height (P F)) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun F => h F.val F.property) (lt_top_iff_ne_top.mpr hb)
  obtain ⟨F₀, hF₀⟩ := ENat.exists_eq_iSup_of_lt_top hsup
  have hmax (F : T) : Order.height (P F) ≤ Order.height (P F₀) := by
    rw [hF₀]
    exact le_iSup (fun F : T => Order.height (P F)) F
  have hbound : Order.height (P F₀) ≤ b := h F₀.val F₀.property
  have hle : (Submodule.span O S).map f ≤ P F₀ := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    let F : T := ⟨insert x F₀.val, by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact F₀.property hy⟩
    have hsub : P F₀ ≤ P F := by
      apply Submodule.map_mono
      apply Submodule.span_mono
      exact fun y hy => Finset.mem_insert_of_mem hy
    have heq : P F = P F₀ := by
      apply le_antisymm _ hsub
      by_contra hn
      have hlt : P F₀ < P F := lt_of_le_not_ge hsub hn
      have hh := Order.height_strictMono hlt (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr hb))
      exact (not_lt_of_ge (hmax F)) hh
    change f x ∈ P F₀
    rw [← heq]
    exact Submodule.mem_map.mpr ⟨x, Submodule.subset_span (Finset.mem_insert_self _ _), rfl⟩
  exact (Order.height_mono hle).trans hbound

theorem solution : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S : Set M) (H : Submodule O M) (b : ℕ∞),
    (∀ F : Finset M, (↑F : Set M) ⊆ S → BlochKatoDuality.lenMod (Submodule.span O (↑F : Set M)) H ≤ b) →
    BlochKatoDuality.lenMod (Submodule.span O S) H ≤ b := by
  intro O M _ _ _ S H b h
  simp only [lenMod_eq_height_map] at h ⊢
  exact height_map_span_le H.mkQ S b h

#check solution
#print axioms solution
