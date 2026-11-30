-- Prove2me | solution 1 for N4Code.hammingDist_row_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:40:24.513836+00:00
-- url     : https://prove2.me/submissions/5f1bd2df-0654-4ed9-8263-ef49d489a5df

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_97.hex_67.Thm_N4Code_dRow_eq_hammingDist
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {m n : ℕ} (h : m = n) (C : Code m) (i j : Fin 4) :
    hammingDist (row (cast (congrArg Code h) C) i) (row (cast (congrArg Code h) C) j) =
      hammingDist (row C i) (row C j) := by
  rw [← dRow_eq_hammingDist, ← dRow_eq_hammingDist]
  rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
  apply Finset.sum_bij (fun t _ => Fin.cast h.symm t)
  · intro t _; simp
  · intro a _ b _ hab
    have hfin : Fin.cast h (Fin.cast h.symm a) = Fin.cast h (Fin.cast h.symm b) := by rw [hab]
    simpa using hfin
  · intro k _
    refine ⟨Fin.cast h k, by simp, ?_⟩
    rfl
  · intro t _
    have hc : (cast (congrArg Code h) C) t = C (Fin.cast h.symm t) := cast_code_apply h C t
    simp [row, colBit, hc]
    by_cases hb : C (Fin.cast h.symm t) i = C (Fin.cast h.symm t) j <;> simp [hb]
end N4Code
