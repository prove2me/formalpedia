-- Prove2me | solution 1 for MetricTSPSublinear.figure_2_3_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:47:10.142211+00:00
-- url     : https://prove2.me/submissions/eee08705-553a-4623-a4fd-ba19d70815a6

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist

open MetricTSPSublinear

theorem solution :
    DoublingMST.IsMetric (fun a b : Fin 3 => if a = b then (0 : ℝ) else 1) ∧
    (∀ a ∈ ({0, 1} : Finset (Fin 3)), ∀ b ∈ ({0, 1} : Finset (Fin 3)),
      treeDist {s((0 : Fin 3), 1)} (fun _ => (1 : ℝ)) a b ≤ if a = b then 0 else 1) ∧
    (∀ a ∈ ({0, 2} : Finset (Fin 3)), ∀ b ∈ ({0, 2} : Finset (Fin 3)),
      treeDist {s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) a b ≤ if a = b then 0 else 1) ∧
    treeDist {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 1 2 =
      treeDist {s((0 : Fin 3), 1)} (fun _ => (1 : ℝ)) 1 0 + treeDist {s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 0 2 ∧
    (if (1 : Fin 3) = 2 then (0 : ℝ) else 1) < treeDist {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 1 2 := by
  -- isolated vertices are reachable only from themselves
  have hiso : ∀ (G : SimpleGraph (Fin 3)) (c : Fin 3), (∀ y, ¬ G.Adj c y) → ∀ y, G.Reachable c y → y = c := by
    intro G c hc y hr
    obtain ⟨p⟩ := hr
    have key : ∀ x z (q : G.Walk x z), x = c → z = c := by
      intro x z q
      induction q with
      | nil => exact id
      | cons h _ _ => intro hx; subst hx; exact absurd h (hc _)
    exact key c y p rfl
  -- single-edge trees
  have hsingle : ∀ (a b x y : Fin 3), a ≠ b →
      treeDist {s(a, b)} (fun _ => (1 : ℝ)) x y = if x = y then 0 else 1 := by
    intro a b x y _
    unfold treeDist pathEdges
    have hG : SimpleGraph.fromEdgeSet ((({s(a, b)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) \ {s(a, b)}) = ⊥ := by
      simp
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.filter_false_of_mem (fun e _ => not_not.mpr (SimpleGraph.Reachable.refl _))]
      simp
    · rw [Finset.filter_true_of_mem]
      · simp [hxy]
      · intro e he
        rw [Finset.mem_singleton] at he
        subst he
        rw [hG, SimpleGraph.reachable_bot]
        exact hxy
  have hd01 := hsingle (0 : Fin 3) 1
  have hd02 := hsingle (0 : Fin 3) 2
  -- the union
  have hU : treeDist {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 1 2 = 2 := by
    unfold treeDist pathEdges
    have h1 : ¬ (SimpleGraph.fromEdgeSet ((({s((0 : Fin 3), 1), s((0 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) \
        {s((0 : Fin 3), 1)})).Reachable 1 2 := by
      intro hr
      have := hiso _ 1 (fun y hy => by
        rw [SimpleGraph.fromEdgeSet_adj] at hy
        obtain ⟨⟨hmem, hne⟩, h1y⟩ := hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h
        · exact hne h
        · rw [Sym2.eq_iff] at h; omega) 2 hr
      exact absurd this (by decide)
    have h2 : ¬ (SimpleGraph.fromEdgeSet ((({s((0 : Fin 3), 1), s((0 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) \
        {s((0 : Fin 3), 2)})).Reachable 1 2 := by
      intro hr
      have := hiso _ 2 (fun y hy => by
        rw [SimpleGraph.fromEdgeSet_adj] at hy
        obtain ⟨⟨hmem, hne⟩, h1y⟩ := hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h
        · rw [Sym2.eq_iff] at h; omega
        · exact hne h) 1 hr.symm
      exact absurd this (by decide)
    rw [Finset.filter_true_of_mem]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h2
  refine ⟨⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs with h <;> simp [h]
  · dsimp only
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  · dsimp only
    by_cases hxz : x = z
    · subst hxz; simp only [if_true]
      have h1 : (0 : ℝ) ≤ if x = y then 0 else 1 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if y = x then 0 else 1 := by split_ifs <;> norm_num
      linarith
    · rw [if_neg hxz]
      by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · rw [if_neg hxy]
        have h2 : (0 : ℝ) ≤ if y = z then 0 else 1 := by split_ifs <;> norm_num
        linarith
  · intro a _ b _; rw [hd01 a b (by decide)]
  · intro a _ b _; rw [hd02 a b (by decide)]
  · rw [hU, hd01 1 0 (by decide), hd02 0 2 (by decide)]; norm_num [Fin.ext_iff]
  · rw [hU]; norm_num [Fin.ext_iff]
