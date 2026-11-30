-- Prove2me | solution 1 for BatchMaxService.Metric.steiner_le_walkLength
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:18:38.813505+00:00
-- url     : https://prove2.me/submissions/f0a85f80-b649-4fef-a5be-8ba5977c3879

import Theorems.hex_fa.hex_24.Thm_BatchMaxService_Metric_parent_certificate_isTree
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
open BatchMaxService.Metric
theorem G_walkLength_cons2 {n : ℕ} [MetricSpace (Fin n)] (a b : Fin n) (l : List (Fin n)) :
    walkLength (a :: b :: l) = dist a b + walkLength (b :: l) := by
  simp [walkLength]
theorem G_walkLength_nonneg {n : ℕ} [MetricSpace (Fin n)] (l : List (Fin n)) :
    0 ≤ walkLength l := by
  unfold walkLength
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨uv, -, rfl⟩ := hx
  exact dist_nonneg
theorem G_walk_tree {n : ℕ} [MetricSpace (Fin n)] :
    ∀ w : List (Fin n), w ≠ [] → ∃ (E : Finset (Sym2 (Fin n))) (root : Fin n)
      (rank : Fin n → ℕ) (par : Fin n → Fin n),
      root ∈ w.toFinset ∧
      (∀ y ∈ w.toFinset, y ≠ root → par y ∈ w.toFinset ∧ rank (par y) < rank y ∧ s(par y, y) ∈ E) ∧
      (∀ e ∈ E, ∃ y ∈ w.toFinset, y ≠ root ∧ e = s(par y, y)) ∧
      treeWeight (⟨w.toFinset, E⟩ : MetricTree n) ≤ walkLength w := by
  classical
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons x0 w ih =>
    intro _
    cases w with
    | nil =>
      refine ⟨∅, x0, fun _ => 0, id, by simp, ?_, by simp, ?_⟩
      · intro y hy hne; simp at hy; exact absurd hy hne
      · simp [treeWeight, walkLength]
    | cons v1 rest =>
      obtain ⟨E, root, rank, par, hroot, hpar, hE, hw⟩ := ih (by simp)
      set V := (v1 :: rest).toFinset with hV
      have hv1 : v1 ∈ V := by simp [hV]
      have hlen := G_walkLength_cons2 x0 v1 rest
      by_cases hx0 : x0 ∈ V
      · have hVeq : (x0 :: v1 :: rest).toFinset = V := by
          rw [List.toFinset_cons, Finset.insert_eq_of_mem hx0]
        rw [hVeq]
        refine ⟨E, root, rank, par, hroot, hpar, hE, ?_⟩
        rw [hlen]; linarith [dist_nonneg (x := x0) (y := v1)]
      · have hVeq : (x0 :: v1 :: rest).toFinset = insert x0 V := by
          rw [List.toFinset_cons]
        rw [hVeq]
        set M := V.sup rank
        refine ⟨insert s(v1, x0) E, root, Function.update rank x0 (M + 1),
          Function.update par x0 v1, Finset.mem_insert_of_mem hroot, ?_, ?_, ?_⟩
        · intro y hy hyr
          rcases Finset.mem_insert.1 hy with rfl | hyV
          · simp only [Function.update_self]
            have hv1x : v1 ≠ y := fun h => hx0 (h ▸ hv1)
            refine ⟨Finset.mem_insert_of_mem hv1, ?_, Finset.mem_insert_self _ _⟩
            rw [Function.update_of_ne hv1x]
            exact Nat.lt_succ_of_le (Finset.le_sup hv1)
          · have hyx : y ≠ x0 := fun h => hx0 (h ▸ hyV)
            obtain ⟨hp, hr, he⟩ := hpar y hyV hyr
            have hpx : par y ≠ x0 := fun h => hx0 (h ▸ hp)
            simp only [Function.update_of_ne hyx, Function.update_of_ne hpx]
            exact ⟨Finset.mem_insert_of_mem hp, hr, Finset.mem_insert_of_mem he⟩
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | heE
          · refine ⟨x0, Finset.mem_insert_self _ _, fun h => hx0 (h ▸ hroot), ?_⟩
            simp
          · obtain ⟨y, hyV, hyr, rfl⟩ := hE e heE
            have hyx : y ≠ x0 := fun h => hx0 (h ▸ hyV)
            exact ⟨y, Finset.mem_insert_of_mem hyV, hyr, by simp [Function.update_of_ne hyx]⟩
        · have hnot : s(v1, x0) ∉ E := by
            intro h
            obtain ⟨y, hyV, hyr, hy⟩ := hE _ h
            have hxm : x0 ∈ s(par y, y) := hy ▸ Sym2.mem_mk_right v1 x0
            rcases Sym2.mem_iff.1 hxm with h1 | h1
            · exact hx0 (h1 ▸ (hpar y hyV hyr).1)
            · exact hx0 (h1 ▸ hyV)
          unfold treeWeight at hw ⊢
          simp only at hw ⊢
          rw [Finset.sum_insert hnot, hlen]
          have : edgeLength s(v1, x0) = dist x0 v1 := by
            simp [edgeLength, dist_comm]
          rw [this]; linarith
theorem solution {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n))
    (w : List (Fin n)) (hw : w ≠ []) (hA : ∀ x ∈ A, x ∈ w) :
    SteinerCost A ≤ ENNReal.ofReal (walkLength w) := by
  classical
  obtain ⟨E, root, rank, par, hroot, hpar, hE, hwt⟩ := G_walk_tree w hw
  have htree := parent_certificate_isTree w.toFinset E root hroot rank par hpar hE
  have hmem : (⟨w.toFinset, E⟩ : MetricTree n) ∈
      (treeCandidates n).filter fun F => IsTree F ∧ A ⊆ F.vertices := by
    refine Finset.mem_filter.2 ⟨?_, htree, fun x hx => List.mem_toFinset.2 (hA x hx)⟩
    unfold treeCandidates
    refine Finset.mem_image.2 ⟨(w.toFinset, E), ?_, rfl⟩
    simp
  unfold SteinerCost
  calc _ ≤ ENNReal.ofReal (treeWeight (⟨w.toFinset, E⟩ : MetricTree n)) :=
        Finset.inf_le (f := fun F => ENNReal.ofReal (treeWeight F)) hmem
    _ ≤ _ := ENNReal.ofReal_le_ofReal hwt
