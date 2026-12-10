-- Prove2me | solution 1 for EuclideanMeanWidthCore.sumInt_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:55:48.744297+00:00
-- url     : https://prove2.me/submissions/d954a2d3-0613-462b-aef4-e3c2ecdaf432

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
import Theorems.hex_99.hex_63.Thm_EuclideanMeanWidthCore_sumInt_add

open EuclideanMeanWidthCore

theorem solution (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    induction n with
    | zero => rfl
    | succ k ihk =>
      have h0 : sumInt (k + 1) (fun _ => (0 : Int)) = sumInt k (fun _ => (0 : Int)) + 0 := rfl
      have hprev := ihk (fun i _ => Fin.elim0 i)
      omega
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumInt_add]
