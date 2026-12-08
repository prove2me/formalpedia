-- Prove2me | solution 1 for CityLyu.completeness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:20.952759+00:00
-- url     : https://prove2.me/submissions/f25b99a9-3e6b-496c-bac7-47850e3aa0e4

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem red_add (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a + b) = red q a + red q b := by
  funext i; simp [red]

theorem red_sub (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a - b) = red q a - red q b := by
  funext i; simp [red]

theorem red_mulVec {m k : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin k) ℤ) (c : Fin k → ℤ) :
    red q (S.mulVec c) = (S.map (Int.cast : ℤ → ZMod q)).mulVec (red q c) := by
  funext i
  simp [red, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem A_resp {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    A.mulVec (red q (y + S.mulVec c)) = A.mulVec (red q y) + (pk A S).mulVec (red q c) := by
  rw [red_add, Matrix.mulVec_add, red_mulVec, Matrix.mulVec_mulVec, pk]

end CityLyuSol

open Finset

theorem solution {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (b : ℤ) (y : Fin m → ℤ) (c : Fin k → ℤ)
    (t : CityLyu.Transcript n m k q) (ht : CityLyu.honest A S b y c = some t) :
    CityLyu.Verify A (CityLyu.pk A S) b t.1 t.2.1 t.2.2 := by
  unfold CityLyu.honest at ht
  split_ifs at ht with hin
  obtain rfl := Option.some.inj ht
  exact ⟨CityLyuSol.A_resp A S y c, hin⟩
