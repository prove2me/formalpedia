-- Prove2me | solution 2 for BianchiIX.measurableSet_survivingSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:41.51602+00:00
-- url     : https://prove2.me/submissions/ef3c9e5d-d939-45ba-b2fe-11fba9f8b4ef

import Definitions.hex_bc.hex_bf.Def_BianchiIX_Statistics_StoppedMass
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.JacobianOneDim

open BianchiIX
noncomputable section
open Set MeasureTheory
open scoped ENNReal
theorem solution {X : Type*} [MeasurableSpace X]
    (K : ℕ → Set X) (hK : ∀ m, MeasurableSet (K m)) : MeasurableSet (survivingSet K) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold survivingSet; first | fun_prop | continuity | measurability | simp_all | aesop)
