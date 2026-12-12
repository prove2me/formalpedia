-- Prove2me | solution 1 for EdgeReconV2.handshaking_and_high_degree_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:28:36.138423+00:00
-- url     : https://prove2.me/submissions/0e61ee11-b276-4e2a-818e-af116b178106

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_81.hex_7f.Thm_EdgeReconV2_filter_length_eq_sum_indicator
import Theorems.hex_7b.hex_66.Thm_EdgeReconV2_sum_map_double

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {n : Nat} (G : SimpleGraph n) (Δ : Nat) (hΔ : 1 ≤ Δ) :
    ((List.finRange n).map (vertexDeg G)).sum = 2 * graphEdgeCount G ∧
    2 * graphEdgeCount G ≤
      (((List.finRange n).filter (fun u => decide (Δ ≤ vertexDeg G u))).map (vertexDeg G)).sum +
      (Δ - 1) * n := by
  have hhand : ((List.finRange n).map (vertexDeg G)).sum = 2 * graphEdgeCount G := by
    -- Split each vertex's neighbors into `v > u` and `v < u`!
    have hsplit_u : ∀ u : Fin n,
        vertexDeg G u =
        ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length +
        ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length := by
      intro u
      unfold vertexDeg
      have haux : ∀ (L : List (Fin n)),
          (L.filter (fun v => G.adj u v)).length =
          (L.filter (fun v => decide (u.val < v.val) && G.adj u v)).length +
          (L.filter (fun v => decide (v.val < u.val) && G.adj u v)).length := by
        intro L
        induction L with
        | nil => rfl
        | cons v vs ih =>
          simp only [List.filter_cons]
          cases hadj : G.adj u v with
          | false => simp [ih]
          | true =>
            have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
            by_cases hlt : u.val < v.val
            · have hnot : ¬ (v.val < u.val) := by omega
              simp [hlt, hnot, ih]; omega
            · have hgt : v.val < u.val := by
                have : u.val ≠ v.val := fun hv => hne (Fin.ext hv); omega
              simp [hlt, hgt, ih]; omega
      exact haux (List.finRange n)
    -- Sum of `u < v` counts = graphEdgeCount G; sum of `v < u` counts = graphEdgeCount G by swap + symm!
    have hsum_add : ∀ {α : Type} (L : List α) (f g : α → Nat),
        (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
      intro α L f g
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have h1 : ((List.finRange n).map (vertexDeg G)).sum =
        ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length)).sum +
        ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length)).sum := by
      rw [← hsum_add]
      congr 1; apply List.map_congr_left; intro u _; exact hsplit_u u
    have hupper : ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length)).sum =
        graphEdgeCount G := by
      unfold graphEdgeCount graphEdgeList allPairs
      rw [List.filter_flatMap, List.length_flatMap]
      congr 1; apply List.map_congr_left; intro u _
      clear h1 hsplit_u
      induction (List.finRange n) with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hlt : u.val < v.val
        · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte, List.filter_cons]
          cases G.adj u v <;> simp [ih]
        · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
    have hlower : ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length)).sum =
        graphEdgeCount G := by
      rw [← hupper]
      -- Swap double sum and use G.symm!
      have hswap1 : ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length)).sum =
          ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if decide (v.val < u.val) && G.adj u v then 1 else 0)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_indicator _ _
      have hswap2 : ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length)).sum =
          ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if decide (u.val < v.val) && G.adj u v then 1 else 0)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_indicator _ _
      rw [hswap1, hswap2, sum_map_double]
      congr 1; apply List.map_congr_left; intro v _
      congr 1; apply List.map_congr_left; intro u _
      rw [G.symm u v]
    rw [h1, hupper, hlower]; omega
  refine ⟨hhand, ?_⟩
  rw [← hhand]
  -- Split vertex sum into deg ≥ Δ and deg < Δ (each vertex with deg < Δ contributes ≤ Δ - 1)!
  have haux : ∀ (L : List (Fin n)),
      (L.map (vertexDeg G)).sum ≤
      ((L.filter (fun u => decide (Δ ≤ vertexDeg G u))).map (vertexDeg G)).sum +
      (Δ - 1) * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      by_cases h : Δ ≤ vertexDeg G u
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [Nat.mul_succ]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_succ]; omega
  have hfin := haux (List.finRange n)
  rw [List.length_finRange] at hfin
  exact hfin
