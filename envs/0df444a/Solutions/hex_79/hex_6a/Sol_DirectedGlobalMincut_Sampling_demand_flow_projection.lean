-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.demand_flow_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:46.312055+00:00
-- url     : https://prove2.me/submissions/15b61924-ca40-4389-b134-4a1ba28bec20

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace DFP

variable {n m : ℕ}

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

lemma bal_s (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma proj_eq (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (e : Fin m) :
    warmProjection G r T g e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · rw [dif_pos h, Finset.sum_eq_single ⟨G.head e, h⟩]
    · by_cases he : e ∈ G.arcs
      · simp [he]
      · rw [if_neg (by tauto)]
        apply hg.2.1
        rw [warm_graph]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact he hmem.2.1
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hb (Subtype.ext h2.symm)
    · simp
  · rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact v.2 (h2 ▸ (not_not.mp h))

lemma proj_sum (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    ∑ e, warmProjection G r T g e = ((n - 1 : ℕ) : ℝ) := by
  simp_rw [proj_eq G r T q g hg]
  rw [Finset.sum_comm]
  have : ∀ v : {v : Fin n // v ≠ r}, (∑ e : Fin m,
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0)) = 1 := by
    intro v
    rw [← bal_s G r T q g hg v, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ G.arcs)]
    · apply Finset.sum_congr rfl; intro e he; simp [he]
    · intro e _ he; simp [he]
  simp_rw [this]
  simp [Fintype.card_subtype_compl]

lemma proj_lin (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) {k : ℕ} (c : Fin k → ℝ)
    (gi : Fin k → (WarmNode r T × WarmNode r T) → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hm : ∀ a, ∑ i, c i * gi i a = g a) (e : Fin m) :
    ∑ i, c i * warmProjection G r T (gi i) e = warmProjection G r T g e := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · simp only [dif_pos h]; exact hm _
  · simp [dif_neg h]

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    (∀ e, 0 ≤ warmProjection G r T g e) ∧
    (∀ v, v ≠ r → ∑ e ∈ G.arcs.filter (fun e => G.head e = v), warmProjection G r T g e = 1) ∧
    ∑ e, warmProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
    ((∀ e, 0 ≤ q e) → FeasibleFlow (warmNetwork G r T q) g → ∀ e, warmProjection G r T g e ≤ q e) := by
  refine ⟨fun e => ?_, fun v hv => ?_, proj_sum G r T q g hg, fun hq hf e => ?_⟩
  · unfold warmProjection; split_ifs
    · exact hg.1 _
    · exact le_refl _
  · rw [← bal_s G r T q g hg ⟨v, hv⟩]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    unfold warmProjection
    have hne : G.head e ≠ r := he.2 ▸ hv
    rw [dif_pos hne]
    congr 3
    exact Subtype.ext he.2
  · unfold warmProjection
    split_ifs with hne
    · by_cases ha : ((Sum.inl ⟨G.head e, hne⟩ : WarmNode r T), (Sum.inr (Sum.inl e) : WarmNode r T)) ∈
          (warmNetwork G r T q).graph.arcs
      · have := hf.2 _ ha
        simp only [warmNetwork] at this
        exact (ENNReal.ofReal_le_ofReal_iff (hq e)).1 this
      · rw [hg.2.1 _ ha]; exact hq e
    · exact hq e

end DFP

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    (∀ e, 0 ≤ warmProjection G r T g e) ∧
    (∀ v, v ≠ r → ∑ e ∈ G.arcs.filter (fun e => G.head e = v), warmProjection G r T g e = 1) ∧
    ∑ e, warmProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
    ((∀ e, 0 ≤ q e) → FeasibleFlow (warmNetwork G r T q) g → ∀ e, warmProjection G r T g e ≤ q e) :=
  DFP.main G r T q g hg
