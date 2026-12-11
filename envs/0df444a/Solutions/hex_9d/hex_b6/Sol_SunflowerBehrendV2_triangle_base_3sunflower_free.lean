-- Prove2me | solution 1 for SunflowerBehrendV2.triangle_base_3sunflower_free
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:57:29.006264+00:00
-- url     : https://prove2.me/submissions/7a9a28eb-0b50-4d7f-9103-7dc003ed745e

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution :
    let F_tri : List (List Nat) := [[0, 1], [1, 2], [0, 2]]
    F_tri.length = 3 ∧
    AllUniform 2 F_tri ∧
    PairwiseDistinctSets F_tri ∧
    SunflowerFree 3 F_tri ∧
    (∀ A ∈ F_tri, ∀ x ∈ A, x < 3) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl <;> refine ⟨?_, rfl⟩ <;> simp [NoDup]
  · simp only [PairwiseDistinctSets, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro B hB heq
      rcases hB with rfl | rfl
      · have := (heq 0).mp (by simp); simp at this
      · have := (heq 1).mp (by simp); simp at this
    · intro B hB heq
      subst hB
      have := (heq 1).mp (by simp); simp at this
    · intro B hB; cases hB
  · intro P hP hSF
    rcases hSF with ⟨hPlen, hPdist, ⟨C, hC⟩⟩
    match P with
    | [S0, S1, S2] =>
        have h0in : S0 ∈ ([[0, 1], [1, 2], [0, 2]] : List (List Nat)) := hP S0 (by simp)
        have h1in : S1 ∈ ([[0, 1], [1, 2], [0, 2]] : List (List Nat)) := hP S1 (by simp)
        have h2in : S2 ∈ ([[0, 1], [1, 2], [0, 2]] : List (List Nat)) := hP S2 (by simp)
        have h01 : ¬ setEq S0 S1 := hPdist 0 1 (by simp) (by simp) (by decide)
        have h02 : ¬ setEq S0 S2 := hPdist 0 2 (by simp) (by simp) (by decide)
        have h12 : ¬ setEq S1 S2 := hPdist 1 2 (by simp) (by simp) (by decide)
        have hC01 : ∀ x, (x ∈ S0 ∧ x ∈ S1) ↔ C x := hC 0 1 (by simp) (by simp) (by decide)
        have hC02 : ∀ x, (x ∈ S0 ∧ x ∈ S2) ↔ C x := hC 0 2 (by simp) (by simp) (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h0in h1in h2in
        rcases h0in with rfl | rfl | rfl <;>
        rcases h1in with rfl | rfl | rfl <;>
        rcases h2in with rfl | rfl | rfl
        all_goals first
          | exact absurd (fun _ => Iff.rfl) h01
          | exact absurd (fun _ => Iff.rfl) h02
          | exact absurd (fun _ => Iff.rfl) h12
          | (have h_mem := (hC01 0).mp ⟨by decide, by decide⟩; have h_bad := (hC02 0).mpr h_mem; exfalso; revert h_bad; decide)
          | (have h_mem := (hC01 1).mp ⟨by decide, by decide⟩; have h_bad := (hC02 1).mpr h_mem; exfalso; revert h_bad; decide)
          | (have h_mem := (hC01 2).mp ⟨by decide, by decide⟩; have h_bad := (hC02 2).mpr h_mem; exfalso; revert h_bad; decide)
    | [] => simp at hPlen
    | [_] => simp at hPlen
    | [_, _] => simp at hPlen
    | _ :: _ :: _ :: _ :: _ => simp at hPlen
  · intro A hA x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl <;> (simp at hx; omega)
