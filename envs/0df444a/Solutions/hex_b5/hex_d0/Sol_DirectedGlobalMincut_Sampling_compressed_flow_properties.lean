-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.compressed_flow_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:32:36.29105+00:00
-- url     : https://prove2.me/submissions/b6fffb3e-cf59-47cd-951c-31f2d2c03659

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2
import Theorems.hex_c3.hex_6c.Thm_DirectedGlobalMincut_Sampling_lemma_4_3

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace CF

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

lemma cap (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : FeasibleFlow (warmNetwork G r T q) g) (e : Fin m) :
    warmProjection G r T g e ≤ q e := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · rw [dif_pos h]
    by_cases he : e ∈ G.arcs
    · have hmem : ((.inl ⟨G.head e, h⟩, .inr (.inl e)) : WarmNode r T × WarmNode r T) ∈
          (warmNetwork G r T q).graph.arcs := by
        rw [warm_graph]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he, rfl⟩
      have h2 := hg.2 _ hmem
      have hc : (warmNetwork G r T q).capacity (.inl ⟨G.head e, h⟩, .inr (.inl e)) =
          ENNReal.ofReal (q e) := rfl
      rw [hc, ENNReal.ofReal_le_ofReal_iff (hq e)] at h2
      exact h2
    · have : g (.inl ⟨G.head e, h⟩, .inr (.inl e)) = 0 := by
        apply hg.1.2.1
        rw [warm_graph]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact he hmem.2.1
      rw [this]; exact hq e
  · rw [dif_neg h]; exact hq e

theorem cf (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    (∃ g, FeasibleFlow (compressedNetwork G r T q) g) ∧
    ∀ g, FeasibleFlow (compressedNetwork G r T q) g →
      (∀ e, compressedProjection G r T g e ≤ q e) ∧
      ∑ e, compressedProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
      ∀ S, IsRootedCut r S →
        2 ≤ cutWeight G (fun e => incidence T e + compressedProjection G r T g e) S := by
  obtain ⟨hq0, x, hx, hxq⟩ := hq
  refine ⟨?_, ?_⟩
  · obtain ⟨g0, hg0, _⟩ := claim_4_2 G r T hT q x hq0 hx hxq
    obtain ⟨g, hg, _⟩ := (lemma_4_3 G r T hT q hq0 (warmProjection G r T g0)).mpr ⟨g0, hg0, rfl⟩
    exact ⟨g, hg⟩
  · intro g hg
    obtain ⟨g0, hg0, hp⟩ := (lemma_4_3 G r T hT q hq0 (compressedProjection G r T g)).mp ⟨g, hg, rfl⟩
    rw [← hp]
    exact ⟨cap G r T q hq0 g0 hg0, proj_sum G r T q g0 hg0.1, claim_4_1 G r T hT q g0 hg0.1⟩

end CF

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    (∃ g, FeasibleFlow (compressedNetwork G r T q) g) ∧
    ∀ g, FeasibleFlow (compressedNetwork G r T q) g →
      (∀ e, compressedProjection G r T g e ≤ q e) ∧
      ∑ e, compressedProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
      ∀ S, IsRootedCut r S →
        2 ≤ cutWeight G (fun e => incidence T e + compressedProjection G r T g e) S :=
  CF.cf G r T hT q hq
