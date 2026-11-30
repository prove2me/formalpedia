-- Prove2me | solution 1 for FullHolant.Supplement.proposition_F_A_1_affine_support_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:59:34.490136+00:00
-- url     : https://prove2.me/submissions/52ef5241-19d9-4d7b-9369-f6a0878453d0

import Mathlib

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 200000 in
theorem solution :
    let bm : List ℕ → ℕ := fun B => (B.map (fun i => 2 ^ i)).sum
    let parts6 : List (List (List ℕ)) := [[[0, 1, 2, 3, 4, 5]]]
    let parts42 : List (List (List ℕ)) :=
      ((List.range 6).sublists.filter (fun B => B.length = 2)).map
        (fun B => [B, (List.range 6).filter (fun i => i ∉ B)])
    let parts222 : List (List (List ℕ)) :=
      [[[0,1],[2,3],[4,5]], [[0,1],[2,4],[3,5]], [[0,1],[2,5],[3,4]],
       [[0,2],[1,3],[4,5]], [[0,2],[1,4],[3,5]], [[0,2],[1,5],[3,4]],
       [[0,3],[1,2],[4,5]], [[0,3],[1,4],[2,5]], [[0,3],[1,5],[2,4]],
       [[0,4],[1,2],[3,5]], [[0,4],[1,3],[2,5]], [[0,4],[1,5],[2,3]],
       [[0,5],[1,2],[3,4]], [[0,5],[1,3],[2,4]], [[0,5],[1,4],[2,3]]]
    let span : List (List ℕ) → List ℕ := fun bl =>
      (bl.sublists.map (fun c => (c.map bm).foldl (fun x y => x ^^^ y) 0)).dedup
    let cosets : List (List ℕ) → List ℕ := fun bl =>
      (List.range 64).map (fun a => ((span bl).map (fun l => 2 ^ (a ^^^ l))).sum)
    let distinct : List (List (List ℕ)) → ℕ := fun ps => (ps.flatMap cosets).dedup.length
    parts42.length = 15 ∧ parts222.length = 15 ∧
    (∀ bl ∈ parts6 ++ parts42 ++ parts222,
        (bl.flatten).Perm (List.range 6) ∧ (∀ B ∈ bl, B.length % 2 = 0) ∧
        ∀ l ∈ span bl, ((List.range 6).filter (fun i => l.testBit i)).length % 2 = 0) ∧
    distinct parts6 = 32 ∧ distinct parts42 = 240 ∧ distinct parts222 = 120 ∧
    distinct (parts6 ++ parts42 ++ parts222) = 392 := by
  intro bm parts6 parts42 parts222 span cosets distinct
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
