-- Prove2me | solution 1 for DensityHalesJewett.GrahamRothschild.lines
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:06.511033+00:00
-- url     : https://prove2.me/submissions/22eeca5a-e7e5-4cab-bcb6-ed1ec7707d11

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Theorems.hex_da.hex_7c.Thm_DensityHalesJewett_GrahamRothschild_exists_lines
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_86.hex_0b.Thm_DensityHalesJewett_Subspace_mapLine_eq_composeLine
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


section
@[expose] public section
open Finset
open Combinatorics
namespace DensityHalesJewett
namespace GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
private lemma isLineBound_of_bound_le {k r m : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (n : ℕ)
    (hn : bound k r m ≤ n) : IsLineBound k r m n := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Nat.sInf_mem (exists_lines (Fin k) (Fin r) m) n hn
private lemma composeLine_reindex {β : Type*} (e : α ≃ β)
    (V : Combinatorics.Subspace (Fin m) β (Fin n)) (l : Combinatorics.Line α (Fin m)) :
    composeLine (V.reindex (Equiv.refl _) e.symm (Equiv.refl _)) l
      = Combinatorics.Line.map e.symm (composeLine V (l.map e)) := by
  apply Combinatorics.Line.ext
  funext i
  cases h : V.idxFun i <;>
    simp [composeLine, Combinatorics.Subspace.reindex, Combinatorics.Line.map, h]
end GrahamRothschild
end DensityHalesJewett
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
namespace DensityHalesJewett.GrahamRothschild
theorem _root_.solution (α C : Type*) [Fintype α] [Nontrivial α] [Fintype C] [Nonempty C]
    [DecidableEq α] (m n : ℕ)
    (hn : bound (Fintype.card α) (Fintype.card C) m ≤ n)
    (χ : Combinatorics.Line α (Fin n) → C) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      ∃ c, ∀ l : Combinatorics.Line α (Fin m), χ (Subspace.mapLine V l) = c := by
  obtain ⟨V, c, hc⟩ :=
    isLineBound_of_bound_le (k := Fintype.card α) (r := Fintype.card C) (m := m)
      (le_trans one_le_two Fintype.one_lt_card) Fintype.card_pos n hn
      fun l ↦ Fintype.equivFin C (χ (l.map (Fintype.equivFin α).symm))
  refine ⟨V.reindex (Equiv.refl _) (Fintype.equivFin α).symm (Equiv.refl _),
    (Fintype.equivFin C).symm c, ?_⟩
  intro l
  rw [Subspace.mapLine_eq_composeLine, composeLine_reindex, ← hc (l.map (Fintype.equivFin α)),
    Equiv.symm_apply_apply]
end DensityHalesJewett.GrahamRothschild
