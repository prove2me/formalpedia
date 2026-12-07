-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.bounded_probability_root_classification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:34.305168+00:00
-- url     : https://prove2.me/submissions/407841e8-daa8-493c-89d1-0f986ef8ab95

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

private theorem expNegOneExactlyAtZero (v : Mass) :
    Immigration.expNegExtended v = 1 ↔ v = 0 := by
  by_cases hv : v = ⊤
  · simp [hv,Immigration.expNegExtended]
  constructor
  · intro h
    have hh := congrArg ENNReal.toReal h
    simp only [Immigration.expNegExtended, if_neg hv, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_one, Real.exp_eq_one_iff, neg_eq_zero] at hh
    exact ((ENNReal.toReal_eq_zero_iff v).mp hh).resolve_right hv
  · rintro rfl
    simp [Immigration.expNegExtended]

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (h : ∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended (Progeny.rightmostRoot (Mechanism.psi T) * (x : Mass))) :
    (∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} = 1) ↔
      ¬ SupercriticalMechanism (Mechanism.psi T) := by
  rw [← Kyprianou.Ch10.Grey.positive_root_iff_supercritical T hk hg,not_lt,nonpos_iff_eq_zero]
  constructor
  · intro hAll
    have h1 := (h 1 zero_lt_one).symm.trans (hAll 1 zero_lt_one)
    simpa using (expNegOneExactlyAtZero _).mp h1
  · intro hr x hx
    rw [h x hx,hr,zero_mul,expNegOneExactlyAtZero]
