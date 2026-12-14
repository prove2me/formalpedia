-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_path_support
-- status  : ACCEPTED   (disprove)
-- author  : @jonas
-- created : 2026-12-14T14:30:57.286454+00:00
-- url     : https://prove2.me/submissions/9d78e71a-158b-4fcf-85ff-db2fe4db36a4

import Definitions.hex_c5.hex_64.Def_DynApproxIdx_Main_NativeGoodPathSupport

open DynApproxIdx.Main

theorem solution : ¬ NativeGoodPathSupport.Spec := by
  rintro ⟨c, _, e, h⟩
  obtain ⟨l, p, hl⟩ := h 1 one_pos
  obtain ⟨edit, query, K, d, _, _, _, _, run⟩ := hl 1 1 one_pos
  let L := Real.logb 2 2
  obtain ⟨q, hq⟩ := exists_nat_gt (K * 2 * (c^1 * L^1 / (Nat.factorial 1 : ℝ)) * L^e)
  let P := List.replicate (q+1) (0 : ℕ)
  let σ : List Op := [.ins 0 0, .ins 0 0, .qry .oneH P]
  have allowed : RestrictedSeq 1 2 σ := by
    refine ⟨?_, by decide, by simp [σ], ?_, ?_⟩
    · simp [ValidSeq, ValidFrom, Op.Valid, Op.apply, σ, P]
    · intro i hi
      have : i < 2 := lt_of_lt_of_le hi (min_le_left _ _)
      interval_cases i <;> exact ⟨0, 0, rfl⟩
    · intro i h₂ hi
      have : i ≤ 3 := hi
      interval_cases i <;> simp [σ, textAt, Op.apply]
  obtain ⟨_, _, _, sc, M, X, E, N, C, _, _, fits, room, _⟩ := run 1 le_rfl 2 σ allowed _ le_rfl
  have large := ((fits 2 (.qry .oneH P) rfl).query .oneH P rfl).1
  simp only [P, List.length_replicate] at large
  apply (not_le_of_gt hq)
  refine le_trans ?_ room
  exact_mod_cast (by omega : q ≤ 129+X+N*E+2*M+8+C)
