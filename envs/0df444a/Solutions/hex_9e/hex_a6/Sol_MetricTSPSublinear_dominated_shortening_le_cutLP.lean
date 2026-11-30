-- Prove2me | solution 1 for MetricTSPSublinear.dominated_shortening_le_cutLP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:37:21.862277+00:00
-- url     : https://prove2.me/submissions/6bf8cf7c-28fc-46b9-bd82-0389db93f738

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (hE : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsAcyclic)
    (w' : Sym2 (Fin n) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w' e) (hdom : ∀ u v, treeDist E w' u v ≤ d u v) :
    ∑ e ∈ E, w' e ≤ cutLP d Finset.univ := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨x₀⟩⟩
  · have hE0 : E = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro _; induction e using Sym2.ind with | _ a _ => exact hn.false a
    subst hE0
    have := cutLP_weak_duality d hd Finset.univ (fun _ => 0)
      ⟨fun _ => le_rfl, fun _ _ => rfl, fun u _ v _ _ => by
        simp only [Finset.sum_const_zero]; exact le_trans (le_of_eq rfl) (by
          rcases hd with ⟨h0, hs, ht⟩
          have h1 := ht u v u
          rw [(h0 u u).2 rfl, hs v u] at h1; linarith)⟩
    simpa using this
  -- the side of each edge away from x₀
  set H : Sym2 (Fin n) → SimpleGraph (Fin n) :=
    fun e => SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e}) with hH
  set side : Sym2 (Fin n) → Finset (Fin n) :=
    fun e => Finset.univ.filter (fun v => ¬ (H e).Reachable x₀ v) with hside
  set y : Finset (Fin n) → ℝ := fun A => ∑ e ∈ E, if side e = A then w' e else 0 with hy
  have hx₀ : ∀ e, x₀ ∉ side e := by
    intro e; simp [hside]
  have hne : ∀ e ∈ E, (side e).Nonempty := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hloop _ he (by simp [h])
      have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj a b := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hab⟩
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hE hadj
      rw [SimpleGraph.isBridge_iff] at hbr
      have hnr : ¬ (H s(a, b)).Reachable a b := by
        intro hr; apply hbr
        have : H s(a, b) = (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).deleteEdges {s(a, b)} := by
          ext x z
          simp only [hH, SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
            Finset.mem_coe, Set.mem_singleton_iff]
          tauto
        rw [this] at hr; exact hr
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have ha : (H s(a, b)).Reachable x₀ a := by
        by_contra h
        have : a ∈ side s(a, b) := by simp [hside, h]
        rw [hcon] at this; simp at this
      have hb : (H s(a, b)).Reachable x₀ b := by
        by_contra h
        have : b ∈ side s(a, b) := by simp [hside, h]
        rw [hcon] at this; simp at this
      exact hnr (ha.symm.trans hb)
  have hfeas : IsDualFeasible d Finset.univ y := by
    refine ⟨fun A => Finset.sum_nonneg (fun e he => by split_ifs <;> simp [hw e he]), ?_, ?_⟩
    · intro A hA
      apply Finset.sum_eq_zero
      intro e he
      rw [if_neg]
      rintro rfl
      exact hA ⟨Finset.subset_univ _, hne e he, fun h => hx₀ e (h ▸ Finset.mem_univ x₀)⟩
    · intro u _ v _ _
      simp only [hy]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      calc ∑ e ∈ E, (if ¬ (u ∈ side e ↔ v ∈ side e) then w' e else 0)
          = ∑ e ∈ E.filter (fun e => ¬ (u ∈ side e ↔ v ∈ side e)), w' e := by
            rw [Finset.sum_filter]
        _ ≤ ∑ e ∈ pathEdges E u v, w' e := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              rw [Finset.mem_filter] at he
              unfold pathEdges
              rw [Finset.mem_filter]
              refine ⟨he.1, fun hr => he.2 ?_⟩
              simp only [hside, Finset.mem_filter, Finset.mem_univ, true_and]
              exact not_congr ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
            · intro e he _
              unfold pathEdges at he
              exact hw e (Finset.mem_filter.mp he).1
        _ = treeDist E w' u v := rfl
        _ ≤ d u v := hdom u v
  have hval : ∑ A, y A = ∑ e ∈ E, w' e := by
    simp only [hy]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [← hval]
  exact cutLP_weak_duality d hd Finset.univ y hfeas
