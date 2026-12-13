-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_reference_bounds_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:45:28.877956+00:00
-- url     : https://prove2.me/submissions/ff80ac55-3ad1-4546-8456-e30e9960158b

import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds

open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable

theorem emptySolution : DynApproxIdx.Main.NativeParseLevelsReferenceBounds.EmptySpec := by
  intro H global j hj e he
  simp [DynApproxIdx.Main.MeasuredSequence.flatten] at he

theorem advanceSolution : DynApproxIdx.Main.NativeParseLevelsReferenceBounds.AdvanceSpec := by
  intro H xs global global' j x' hholds hj hprefix hnew
  intro j' hj' e he
  by_cases hsame : j' = j
  · subst j'
    have he' : e ∈ flatten x' := by simpa [Function.update] using he
    exact hnew e he'
  · have hold := hholds j' hj' e (by simpa [Function.update_of_ne hsame] using he)
    exact Nat.lt_of_lt_of_le hold hprefix.length_le

theorem solution : DynApproxIdx.Main.NativeParseLevelsReferenceBounds.AdvanceSpec := by
  intro H xs global global' j x' hholds hj hprefix hnew
  intro j' hj' e he
  by_cases hsame : j' = j
  · subst j'
    have he' : e ∈ flatten x' := by simpa [Function.update] using he
    exact hnew e he'
  · have hold := hholds j' hj' e (by simpa [Function.update_of_ne hsame] using he)
    exact Nat.lt_of_lt_of_le hold hprefix.length_le
