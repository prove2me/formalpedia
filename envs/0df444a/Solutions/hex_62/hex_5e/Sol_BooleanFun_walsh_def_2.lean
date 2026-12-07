-- Prove2me | solution 2 for BooleanFun.walsh_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.922493+00:00
-- url     : https://prove2.me/submissions/0e3186b3-faa9-4693-9e79-9005da67211a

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
theorem solution : χ S x = ∏ i ∈ S, (-1) ^ (x i).val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
