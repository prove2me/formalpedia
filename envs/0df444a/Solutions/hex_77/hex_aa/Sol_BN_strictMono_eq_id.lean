-- Prove2me | solution 1 for BN.strictMono_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:54:09.528956+00:00
-- url     : https://prove2.me/submissions/5e4201d1-de30-433d-93e1-794096b0b770

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) : f = id := by
  ext i
  exact le_antisymm hf.apply_le hf.le_apply
end BN
