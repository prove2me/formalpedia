-- Prove2me | solution 1 for MeasureTheory.debut_mem_set_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:26:14.640806+00:00
-- url     : https://prove2.me/submissions/093a1d32-3cb5-4c72-afeb-8b2e748ccdab

import Theorems.hex_e7.hex_76.Thm_MeasureTheory_debut_eq_ite
import Theorems.hex_d2.hex_c9.Thm_countable_of_linearOrder_of_locallyFiniteOrderBot
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology


theorem solution {ι Ω : Type*} [ConditionallyCompleteLinearOrder ι]
    {E : Set (ι × Ω)} {n : ι} {ω : Ω} (hfin : {t | n ≤ t ∧ (t, ω) ∈ E}.Finite)
    (h : ∃ t ≥ n, (t, ω) ∈ E) :
    ((debut E n ω).untopA, ω) ∈ E := by
  have hmem : sInf {t | n ≤ t ∧ (t, ω) ∈ E} ∈ {t | n ≤ t ∧ (t, ω) ∈ E} :=
    Set.Nonempty.csInf_mem h hfin
  simp only [debut_eq_ite, ge_iff_le, if_pos h, WithTop.untopD_coe]
  exact hmem.2
