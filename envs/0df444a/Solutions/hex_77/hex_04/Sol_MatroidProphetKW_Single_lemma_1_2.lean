-- Prove2me | solution 1 for MatroidProphetKW.Single.lemma_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:34.021062+00:00
-- url     : https://prove2.me/submissions/a38bbcd2-7ed5-454b-9910-bf52a669fb62

import Definitions.hex_fb.hex_02.Def_MatroidProphetKW_Single_Setting
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MatroidProphetKW.Single

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (M : Matroid α)
    (V R : Finset α) (hV : M.Indep (↑V : Set α)) (hR : M.Indep (↑R : Set α))
    (hcard : V.card = R.card) (hdisj : Disjoint V R) (w' : α → ℝ)
    (hmax : ∀ S : Finset α, S ⊆ V ∪ R → M.Indep (↑S : Set α) → S.card = R.card →
      wt w' S ≤ wt w' R)
    (φ : V ≃ R) (hφ : ∀ v : V, M.Indep (↑(insert (v : α) (R.erase (φ v : α))) : Set α)) :
    ∀ v : V, w' v ≤ w' (φ v)  := by
  classical
  intro v
  have hvR : (v : α) ∉ R := by
    intro hv
    exact Finset.disjoint_left.mp hdisj v.property hv
  have hvER : (v : α) ∉ R.erase (φ v : α) := by
    intro hv
    exact hvR (Finset.mem_of_mem_erase hv)
  have hsub : insert (v : α) (R.erase (φ v : α)) ⊆ V ∪ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact Finset.mem_union_left R v.property
    · exact Finset.mem_union_right V (Finset.mem_of_mem_erase hx)
  have hsize : (insert (v : α) (R.erase (φ v : α))).card = R.card := by
    rw [Finset.card_insert_of_notMem hvER, Finset.card_erase_of_mem (φ v).property]
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨(φ v : α), (φ v).property⟩
    omega
  have hweight := hmax _ hsub (hφ v) hsize
  unfold wt at hweight
  rw [Finset.sum_insert hvER] at hweight
  have hsum := Finset.sum_erase_add R w' (φ v).property
  linarith
