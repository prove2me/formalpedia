-- Prove2me | solution 2 for DefinableSaturated.consistent_with_ch
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T05:13:09.918874+00:00
-- url     : https://prove2.me/submissions/0ff48dce-24bb-463a-a1f1-aa40dd8ccd79

import Mathlib.ModelTheory.Satisfiability
import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Theorems.hex_1e.hex_2e.Thm_Scotts_Cohen_ProductScottReduction_isSatisfiable_scottCH_of_arithmetic_obstruction
import Theorems.hex_04.hex_4c.Thm_Scotts_Cohen_ProductHereditaryCategoryObstruction_arithmetic_obstruction

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

theorem solution :
    (Erdos501.FOL.ZFC ∪
      {Scotts.FOL.ScottStatement.scottCHSentence}).IsSatisfiable := by
  let : Uncountable (Set ℕ) :=
    Cardinal.aleph0_lt_mk_iff.mp
      (Cardinal.mk_set_nat.symm ▸ Cardinal.aleph0_lt_continuum)
  exact
    Scotts.Cohen.ProductScottReduction.isSatisfiable_scottCH_of_arithmetic_obstruction
      (I := Set ℕ) Cardinal.mk_set_nat.le
      Scotts.Cohen.ProductHereditaryCategoryObstruction.arithmetic_obstruction
