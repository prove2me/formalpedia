-- Prove2me | solution 1 for Sublemma.MO.mo_295285_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:40.409138+00:00
-- url     : https://prove2.me/submissions/dcc8d114-2c57-46e7-9590-250a4aff3a64

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Definitions.hex_de.hex_ec.Def_Sublemma_Defs_mo_295285

set_option autoImplicit false

open Sublemma.Defs.mo_295285
open Equiv

private lemma row0 : ∀ k : Fin 5, factCount (rep 0) (k.val + 1) = table 0 k := by
  decide +kernel

private lemma row1 : ∀ k : Fin 5, factCount (rep 1) (k.val + 1) = table 1 k := by
  decide +kernel

private lemma row2 : ∀ k : Fin 5, factCount (rep 2) (k.val + 1) = table 2 k := by
  decide +kernel

private lemma row3 : ∀ k : Fin 5, factCount (rep 3) (k.val + 1) = table 3 k := by
  decide +kernel

private lemma row4 : ∀ k : Fin 5, factCount (rep 4) (k.val + 1) = table 4 k := by
  decide +kernel

private lemma row5 : ∀ k : Fin 5, factCount (rep 5) (k.val + 1) = table 5 k := by
  decide +kernel

private lemma row6 : ∀ k : Fin 5, factCount (rep 6) (k.val + 1) = table 6 k := by
  decide +kernel

theorem solution : ∀ (r : Fin 7) (k : Fin 5), factCount (rep r) (k.val + 1) = table r k := by
  intro r k
  fin_cases r
  · exact row0 k
  · exact row1 k
  · exact row2 k
  · exact row3 k
  · exact row4 k
  · exact row5 k
  · exact row6 k
