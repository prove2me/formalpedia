-- Prove2me | solution 1 for UFThreshold.proposition_S7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T08:40:20.46192+00:00
-- url     : https://prove2.me/submissions/efb74df0-c1bd-4fd6-aaa8-7efa1c069313

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

open UFThreshold

/-! Solution to `UFThreshold.proposition_S7` (Yoshida, Lake, Yamasaki, arXiv:2602.20238v2). Induction on k, using Proposition S4 (proved here as the local lemma `uft_S4`) with r = d k / 2 and R = b k + d k / 2. No reused code. -/

lemma uft_edgeDistLE_refl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) {r : ℝ} (hr : 0 ≤ r) :
    EdgeDistLE G e e r :=
  ⟨0, by simp [edgeDist, SimpleGraph.edist_self], by simpa using hr⟩

lemma uft_edgeDistLE_symm {V : Type*} (G : SimpleGraph V) {e f : G.edgeSet} {r : ℝ}
    (h : EdgeDistLE G e f r) : EdgeDistLE G f e r := by
  obtain ⟨n, hn, hnr⟩ := h
  exact ⟨n, by rw [edgeDist, SimpleGraph.edist_comm]; exact hn, hnr⟩

lemma uft_edgeDistLE_trans {V : Type*} (G : SimpleGraph V) {e f g : G.edgeSet} {r s : ℝ}
    (h1 : EdgeDistLE G e f r) (h2 : EdgeDistLE G f g s) : EdgeDistLE G e g (r + s) := by
  obtain ⟨m, hm, hmr⟩ := h1
  obtain ⟨n, hn, hns⟩ := h2
  have hle : edgeDist G e g ≤ ((m + n : ℕ) : ℕ∞) := by
    rw [ENat.natCast_add, ← hm, ← hn]
    exact SimpleGraph.edist_triangle
  have hne : edgeDist G e g ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  refine ⟨k, hk.symm, ?_⟩
  rw [← hk, ENat.natCast_le_natCast] at hle
  have : (k : ℝ) ≤ (m : ℝ) + n := by exact_mod_cast hle
  linarith
lemma uft_S4 {V : Type*} (G : SimpleGraph V) (N N' : Set G.edgeSet) (hNN' : N ⊆ N')
    (e : G.edgeSet) (heN : e ∈ N) (r R : ℝ) (hr : 0 ≤ r) (hiso : IsIsolatedIn G N' r R e) :
    IsClusteredIn G N (2 * r) (R - r) e := by
  refine ⟨{f | f ∈ N ∧ EdgeDistLE G e f r}, ⟨fun f hf => hf.1, ?_, ?_⟩,
    ⟨heN, uft_edgeDistLE_refl G e hr⟩⟩
  · intro f hf g hg
    have := uft_edgeDistLE_trans G (uft_edgeDistLE_symm G hf.2) hg.2
    rwa [two_mul]
  · intro f hf g hg hfg
    have hef : EdgeDistLE G e f R := by
      have := uft_edgeDistLE_trans G hg.2 (uft_edgeDistLE_symm G hfg)
      rwa [add_sub_cancel] at this
    have hpair := hiso.2 f (hNN' hf.1)
    exact hf.2 ⟨hf.1, by_contra fun hnot => hpair ⟨hef, hnot⟩⟩

theorem solution {V : Type*} (G : SimpleGraph V) (d b : ℕ → ℝ) (hdb : ScaleSeq d b)
    (N : Set G.edgeSet) (k : ℕ) : unclustered G d b N k ⊆ nonIsolated G d b N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro e he
    simp only [unclustered, nonIsolated, Set.mem_sdiff, Set.mem_ofPred_eq] at he ⊢
    refine ⟨ih he.1, fun hiso => he.2 ?_⟩
    have h := uft_S4 G (unclustered G d b N k) (nonIsolated G d b N k) ih e he.1 (d k / 2)
      (b k + d k / 2) (by linarith [(hdb.2.2 k).1]) hiso
    have h1 : 2 * (d k / 2) = d k := by ring
    have h2 : b k + d k / 2 - d k / 2 = b k := by ring
    rwa [h1, h2] at h
