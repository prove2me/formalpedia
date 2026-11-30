-- Prove2me | solution 1 for BN.mem_elimI_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:51:17.615136+00:00
-- url     : https://prove2.me/submissions/8e4d1737-5584-4083-a9f1-1aea094408f9

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {m : ℕ} {a : Fin m.succ} : a ∈ elimI m ↔ a ≠ Fin.last m := by
  constructor
  · intro h
    rcases mem_map.mp h with ⟨i, _, hi⟩
    exact hi ▸ Fin.castSucc_ne_last i
  · intro ha
    refine mem_map.mpr ⟨a.castPred ha, mem_univ _, Fin.castSucc_castPred a ha⟩
end BN
