-- Prove2me | solution 1 for ShapleyFair.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:25.124221+00:00
-- url     : https://prove2.me/submissions/0313149b-ed3c-4ce9-a6ff-33a048606f14

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair Finset

private lemma mem_cube {m : ℕ} {y : Bundle m} (hy : InCube y) : y ∈ bundleCube m :=
  ⟨fun e => (hy e).1, fun e => (hy e).2⟩

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : Allocation n m) (hz : IsWelfareMaximizer I (insert i S) z) :
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (z i) := by
  rw [← hz.2, sum_insert hi, sub_le_iff_le_add, add_le_add_iff_left]
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [coalitionValue, groupWelfare]
  obtain ⟨k, hk⟩ := hs
  let w : Allocation n m := fun j e =>
    if j ∈ S then z j e + (if j = k then z i e else 0) else 0
  have hsum (e : Fin m) : ∑ j ∈ S, w j e = 1 := by
    have h := hz.1.2.2 e
    rw [sum_insert hi] at h
    calc
      _ = ∑ j ∈ S, (z j e + if j = k then z i e else 0) :=
        sum_congr rfl fun j hj => if_pos hj
      _ = _ := by rw [sum_add_distrib, sum_ite_eq' S k, if_pos hk, add_comm]; exact h
  have old (j) (hj : j ∈ S) := hz.1.1 j (mem_insert_of_mem hj)
  have hle (j) (hj : j ∈ S) : z j ≤ w j := by
    intro e
    simp only [w, if_pos hj, le_add_iff_nonneg_right]
    split
    · exact (hz.1.1 i (mem_insert_self i S) e).1
    · exact le_rfl
  have hnn (e) (j) (hj : j ∈ S) : 0 ≤ w j e := (old j hj e).1.trans (hle j hj e)
  have hcube (j) (hj : j ∈ S) : InCube (w j) := fun e =>
    ⟨hnn e j hj, (single_le_sum (f := fun l => w l e) (hnn e) hj).trans_eq (hsum e)⟩
  apply le_trans (b := ∑ j ∈ S, I.value j (w j))
  · exact sum_le_sum fun j hj => (hI.2 j).2.1 (mem_cube (old j hj))
      (mem_cube (hcube j hj)) (hle j hj)
  unfold coalitionValue groupWelfare
  rw [if_neg (show S.Nonempty from ⟨k, hk⟩).ne_empty]
  apply le_csSup
  · refine ⟨∑ j ∈ S, I.value j (fullBundle m), ?_⟩
    rintro a ⟨y, hy, _, _, rfl⟩
    exact sum_le_sum fun j hj => (hI.2 j).2.1 (mem_cube (hy j hj))
      (mem_cube (fun _ => ⟨zero_le_one, le_rfl⟩)) (fun e => (hy j hj e).2)
  · exact ⟨w, hcube, fun j hj => funext fun e => if_neg hj, hsum, rfl⟩
