-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.selected_vector_subgradient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:07:53.495309+00:00
-- url     : https://prove2.me/submissions/303dbc09-8130-423b-9f9b-6eaa65815bad

import Definitions.hex_b6.hex_27.Def_DetTerminalEmbedding1373_Real_solver

set_option autoImplicit false
open scoped ENNReal

namespace DetTerminalEmbedding1373.Real

private lemma foldl_max_ge_init {ι : Type*} (l : List ι) (f : ι → ℝ) (init : ℝ) :
    init ≤ l.foldl (fun b i => max b (f i)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f x)).trans (ih _)

private lemma foldl_max_ge_mem {ι : Type*} (l : List ι) (f : ι → ℝ) (init : ℝ)
    {i : ι} (hi : i ∈ l) : f i ≤ l.foldl (fun b i => max b (f i)) init := by
  induction l generalizing init with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact (le_max_right init (f i)).trans (foldl_max_ge_init xs f _)
    · exact ih _ hmem

private lemma foldl_max_le {ι : Type*} (l : List ι) (f : ι → ℝ) (init M : ℝ)
    (hinit : init ≤ M) (hf : ∀ i ∈ l, f i ≤ M) :
    l.foldl (fun b i => max b (f i)) init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hinit (hf x List.mem_cons_self))
      (fun i hi => hf i (List.mem_cons_of_mem x hi))

private lemma foldl_active_spec {ι : Type*} (l : List ι) (f : ι → ℝ) (acc : Option ι) :
    (∀ j, acc = some j →
      ∃ k, l.foldl (fun a i => match a with
        | none => some i
        | some j => if f j < f i then some i else some j) acc = some k ∧
        f j ≤ f k ∧ ∀ i ∈ l, f i ≤ f k) := by
  induction l generalizing acc with
  | nil =>
    intro j hj; subst hj
    exact ⟨j, rfl, le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    intro j hj; subst hj
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨k, hk_eq, hxk, hxs⟩ := ih (some x) x rfl
      refine ⟨k, hk_eq, le_trans (le_of_lt hlt) hxk, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact hxk
      · exact hxs i hmem
    · obtain ⟨k, hk_eq, hjk, hxs⟩ := ih (some j) j rfl
      refine ⟨k, hk_eq, hjk, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact le_trans (le_of_not_gt hlt) hjk
      · exact hxs i hmem

private lemma activeIndex_spec {N m : ℕ} (hN : 0 < N) (a : Fin N → E m) (c : Fin N → ℝ) (w : E m) :
    ∃ i : Fin N, activeIndex a c w = some i ∧
      objective a c w = |inner ℝ w (a i) - c i| := by
  have hne : List.finRange N ≠ [] := by
    intro h
    have hmem : (⟨0, hN⟩ : Fin N) ∈ List.finRange N := List.mem_finRange _
    rw [h] at hmem; cases hmem
  cases hfr : List.finRange N with
  | nil => exact absurd hfr hne
  | cons x xs =>
    unfold activeIndex objective
    rw [hfr]
    simp only [List.foldl_cons]
    obtain ⟨k, hk_eq, hxk, hxs⟩ :=
      foldl_active_spec xs (fun i => |inner ℝ w (a i) - c i|) (some x) x rfl
    refine ⟨k, ?_, le_antisymm ?_ ?_⟩
    · convert hk_eq using 2
      ext acc j; cases acc <;> simp
    · refine foldl_max_le xs (fun i => |inner ℝ w (a i) - c i|) _ _
        (max_le (abs_nonneg _) hxk) hxs
    · have hk_mem : k ∈ x :: xs := by
        rw [← hfr]; exact List.mem_finRange k
      rcases List.mem_cons.mp hk_mem with rfl | hmem
      · exact (le_max_right 0 _).trans (foldl_max_ge_init xs _ _)
      · exact foldl_max_ge_mem xs (fun i => |inner ℝ w (a i) - c i|) _ hmem

end DetTerminalEmbedding1373.Real

theorem solution {N m : ℕ} (hN : 0 < N)
    (a : Fin N → DetTerminalEmbedding1373.Real.E m) (c : Fin N → ℝ)
    (w : DetTerminalEmbedding1373.Real.E m) :
    ∀ v : DetTerminalEmbedding1373.Real.E m,
      DetTerminalEmbedding1373.Real.objective a c v ≥
        DetTerminalEmbedding1373.Real.objective a c w +
          inner ℝ (DetTerminalEmbedding1373.Real.selectedSubgradient a c w) (v - w) := by
  intro v
  obtain ⟨i, hi_eq, hobj_w⟩ := DetTerminalEmbedding1373.Real.activeIndex_spec hN a c w
  have hsub : DetTerminalEmbedding1373.Real.selectedSubgradient a c w =
      (if inner ℝ w (a i) - c i = 0 then (0 : ℝ)
       else if 0 < inner ℝ w (a i) - c i then 1 else -1) • a i := by
    unfold DetTerminalEmbedding1373.Real.selectedSubgradient
    rw [hi_eq]
  rw [hobj_w, hsub, real_inner_smul_left, inner_sub_right, real_inner_comm v (a i),
    real_inner_comm w (a i)]
  have hobj_v : |inner ℝ v (a i) - c i| ≤ DetTerminalEmbedding1373.Real.objective a c v := by
    unfold DetTerminalEmbedding1373.Real.objective
    exact DetTerminalEmbedding1373.Real.foldl_max_ge_mem _ (fun j => |inner ℝ v (a j) - c j|) 0
      (List.mem_finRange i)
  split_ifs with h0 hpos
  · simp [h0]
    exact (abs_nonneg _).trans hobj_v
  · rw [abs_of_pos hpos, one_mul]
    have hle : inner ℝ v (a i) - c i ≤ |inner ℝ v (a i) - c i| := le_abs_self _
    linarith
  · have hneg : inner ℝ w (a i) - c i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
    rw [abs_of_neg hneg]
    have hle : -(inner ℝ v (a i) - c i) ≤ |inner ℝ v (a i) - c i| := neg_le_abs _
    linarith
