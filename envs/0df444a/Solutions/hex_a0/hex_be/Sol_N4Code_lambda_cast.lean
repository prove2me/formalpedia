-- Prove2me | solution 1 for N4Code.lambda_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:18.443802+00:00
-- url     : https://prove2.me/submissions/051804f5-a4db-4587-b381-4856e78d98b9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {m n : ℕ} (h : m = n) (C : Code m) (ε : ℝ) :
    lambda (cast (congrArg Code h) C) ε = lambda C ε := by
  have hdRow : ∀ y : Word n, ∀ i : Fin 4,
      hammingDist (row (cast (congrArg Code h) C) i) y =
        hammingDist (row C i) (fun k : Fin m => y (Fin.cast h k)) := by
    intro y i
    change dRow (cast (congrArg Code h) C) i y = dRow C i (fun k : Fin m => y (Fin.cast h k))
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
      rw [hc]
      have hcast : Fin.cast h (Fin.cast h.symm t) = t := by
        apply Fin.ext
        simp
      rw [hcast]
  have hd : ∀ y : Word n, dCode (cast (congrArg Code h) C) y = dCode C (fun k => y (Fin.cast h k)) := by
    intro y
    simp [dCode, row0, row1, row2, row3, hdRow y 0, hdRow y 1, hdRow y 2, hdRow y 3]
  unfold lambda
  congr 1
  calc
    (∑ y : Word n, (1 - ε) ^ (n - dCode (cast (congrArg Code h) C) y) * ε ^ (dCode (cast (congrArg Code h) C) y))
        = ∑ y : Word n, (1 - ε) ^ (n - dCode C (fun k => y (Fin.cast h k))) * ε ^ (dCode C (fun k => y (Fin.cast h k))) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hd y]
    _ = ∑ z : Word m, (1 - ε) ^ (m - dCode C z) * ε ^ (dCode C z) := by
          apply Finset.sum_bij (fun y _ => fun k : Fin m => y (Fin.cast h k))
          · intro y _; simp
          · intro a _ b _ hab
            funext k
            have hk : Fin.cast h (Fin.cast h.symm k) = k := by
              apply Fin.ext
              simp
            have ha : a (Fin.cast h (Fin.cast h.symm k)) = b (Fin.cast h (Fin.cast h.symm k)) :=
              congrFun hab (Fin.cast h.symm k)
            rwa [hk] at ha
          · intro z _
            refine ⟨fun j : Fin n => z (Fin.cast h.symm j), by simp, ?_⟩
            funext k
            have hk : Fin.cast h.symm (Fin.cast h k) = k := by
              apply Fin.ext
              simp
            rw [show (fun j : Fin n => z (Fin.cast h.symm j)) (Fin.cast h k) =
              z (Fin.cast h.symm (Fin.cast h k)) by rfl]
            rw [hk]
          · intro y _
            rw [show n - dCode C (fun k => y (Fin.cast h k)) =
              m - dCode C (fun k => y (Fin.cast h k)) by omega]
end N4Code
