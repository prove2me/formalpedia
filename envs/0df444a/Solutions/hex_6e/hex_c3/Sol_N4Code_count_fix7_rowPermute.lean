-- Prove2me | solution 1 for N4Code.count_fix7_rowPermute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:36.741898+00:00
-- url     : https://prove2.me/submissions/806643d8-f7ff-4e2d-a91c-6033803e963b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_76.hex_29.Thm_N4Code_rowPermute_left_inv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4))
    (hρ : rowPermute ρ (colOfNat 7) = colOfNat 7) (C : Code n) :
    count (rowPermutedCode ρ C) 7 = count C 7 := by
  have hfix : ∀ c : Column, colVal (rowPermute ρ c) = 7 ↔ colVal c = 7 := by
    intro c
    constructor
    · intro h
      have hrp : rowPermute ρ c = colOfNat 7 := by
        rw [← colOfNat_colVal (rowPermute ρ c), h]
      have hback : c = rowPermute ρ.symm (colOfNat 7) := by
        have h1 := congrArg (fun x => rowPermute ρ.symm x) hrp
        simpa [rowPermute_left_inv] using h1
      have hcv : colVal c = colVal (rowPermute ρ.symm (colOfNat 7)) := by rw [hback]
      rw [hcv]
      have hrp7 : rowPermute ρ.symm (colOfNat 7) = colOfNat 7 := by
        have h1 := congrArg (fun x => rowPermute ρ.symm x) hρ
        simpa [rowPermute_left_inv] using h1.symm
      rw [hrp7]
      decide
    · intro h
      have hrp : c = colOfNat 7 := by rw [← colOfNat_colVal c, h]
      rw [hrp, hρ]
      decide
  unfold count
  apply Finset.sum_congr rfl
  intro t _
  simp [rowPermutedCode, hfix (C t)]
end N4Code
