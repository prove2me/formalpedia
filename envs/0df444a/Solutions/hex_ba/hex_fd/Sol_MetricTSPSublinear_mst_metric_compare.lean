-- Prove2me | solution 1 for MetricTSPSublinear.mst_metric_compare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:17:06.561403+00:00
-- url     : https://prove2.me/submissions/30d011e1-dccc-418d-bb1a-47725d8d5de8

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

theorem solution {n : ℕ} (d d' : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd0 : ∀ u v, 0 ≤ d u v) (hle : ∀ u v, d u v ≤ d' u v) (hle' : ∀ u v, d' u v ≤ c * d u v) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight d' ∧
      DoublingMST.mstWeight d' ≤ c * DoublingMST.mstWeight d := by
  classical
  have hd0' : ∀ u v, 0 ≤ d' u v := fun u v => (hd0 u v).trans (hle u v)
  have hec0 : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) → ∀ x, 0 ≤ DoublingMST.edgeCost e x := by
    intro e he x
    induction x with
    | _ a b => exact le_min (he a b) (he b a)
  have hec1 : ∀ x, DoublingMST.edgeCost d x ≤ DoublingMST.edgeCost d' x := by
    intro x
    induction x with
    | _ a b => exact min_le_min (hle a b) (hle b a)
  have hec2 : ∀ x, DoublingMST.edgeCost d' x ≤ c * DoublingMST.edgeCost d x := by
    intro x
    induction x with
    | _ a b =>
      show min (d' a b) (d' b a) ≤ c * min (d a b) (d b a)
      rw [mul_min_of_nonneg _ _ hc]
      exact min_le_min (hle' a b) (hle' b a)
  have htw1 : ∀ T, DoublingMST.treeWeight d T ≤ DoublingMST.treeWeight d' T :=
    fun T => Finset.sum_le_sum (fun x _ => hec1 x)
  have htw2 : ∀ T, DoublingMST.treeWeight d' T ≤ c * DoublingMST.treeWeight d T := by
    intro T
    unfold DoublingMST.treeWeight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => hec2 x)
  have hbdd : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) →
      BddBelow {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
        DoublingMST.treeWeight e T = w} := by
    intro e he
    refine ⟨0, ?_⟩
    rintro w ⟨T, _, rfl⟩
    exact Finset.sum_nonneg (fun x _ => hec0 e he x)
  by_cases hex : ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T
  · obtain ⟨T0, hT0⟩ := hex
    have hne : ∀ e : Fin n → Fin n → ℝ,
        ({w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
          DoublingMST.treeWeight e T = w}).Nonempty := fun e => ⟨_, T0, hT0, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold DoublingMST.mstWeight
      refine le_csInf (hne d') ?_
      rintro w ⟨T, hT, rfl⟩
      exact (csInf_le (hbdd d hd0) ⟨T, hT, rfl⟩).trans (htw1 T)
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hε' : 0 < ε / (c + 1) := div_pos hε (by linarith)
      obtain ⟨w, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne d)
        (show DoublingMST.mstWeight d < DoublingMST.mstWeight d + ε / (c + 1) by linarith)
      have h1 : DoublingMST.mstWeight d' ≤ DoublingMST.treeWeight d' T :=
        csInf_le (hbdd d' hd0') ⟨T, hT, rfl⟩
      have h2 : c * DoublingMST.treeWeight d T ≤ c * (DoublingMST.mstWeight d + ε / (c + 1)) :=
        mul_le_mul_of_nonneg_left hlt.le hc
      have h3 : c * (ε / (c + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      nlinarith [htw2 T]
  · push Not at hex
    have hempty : ∀ e : Fin n → Fin n → ℝ,
        {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
          DoublingMST.treeWeight e T = w} = ∅ := by
      intro e
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, _⟩
      exact hex T hT
    unfold DoublingMST.mstWeight
    rw [hempty d, hempty d', Real.sInf_empty]
    simp
