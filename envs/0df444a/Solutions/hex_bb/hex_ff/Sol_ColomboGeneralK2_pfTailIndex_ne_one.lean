-- Prove2me | solution 1 for ColomboGeneralK2.pfTailIndex_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:31:58.977243+00:00
-- url     : https://prove2.me/submissions/ffa90591-d629-4f11-b4e9-230ed75eacf4

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (i : Fin (2 * n)) :
    pfTailIndex n i ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  change (i : Nat) + 2 = 1 at hh
  omega
end ColomboGeneralK2
