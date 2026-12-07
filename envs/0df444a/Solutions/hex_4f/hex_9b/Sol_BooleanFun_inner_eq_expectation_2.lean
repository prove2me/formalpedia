-- Prove2me | solution 2 for BooleanFun.inner_eq_expectation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:28.940111+00:00
-- url     : https://prove2.me/submissions/78fe6122-2c25-4e09-99a1-e8ac658c3fa6

import Definitions.hex_9b.hex_d8.Def_BooleanFun_Auxiliary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.CharP.Pi
import Definitions.hex_e8.hex_e3.Def_BooleanFun_Basic
set_option autoImplicit false
open BooleanFun
open Real BigOperators Function Finset Pi
open RealInnerProductSpace
noncomputable section
variable {α : Type*}
variable {n : ℕ} {f g : BooleanFunc n} {x y : Fin n → Fin 2} {i : Fin n}
variable {S S' : Finset (Fin n)} {v : Fin 2}
theorem solution : ⟪f, g⟫ = 𝐄 (f * g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
