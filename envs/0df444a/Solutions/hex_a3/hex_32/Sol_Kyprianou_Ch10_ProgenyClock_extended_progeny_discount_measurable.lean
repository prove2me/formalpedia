-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:52:10.200006+00:00
-- url     : https://prove2.me/submissions/a079d4e2-58fa-4309-a2a9-5f59ca333e97

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extendedProgenyLaplace)
set_option autoImplicit false

theorem solution (q : Time) :
    Measurable (extendedProgenyLaplace q) := by
  change Measurable (fun a : Mass => extendedProgenyLaplace q a)
  by_cases hq : q = 0
  · subst q
    simpa [extendedProgenyLaplace] using
      (Measurable.ite (measurableSet_singleton (⊤ : Mass))
        measurable_const measurable_const : Measurable (fun a : Mass =>
          if a ∈ ({⊤} : Set Mass) then (0 : Mass) else 1))
  · simp only [extendedProgenyLaplace, if_neg hq]
    have H : Measurable Immigration.expNegExtended :=
      Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ENNReal.measurable_toReal.neg))
    exact H.comp (measurable_const.mul measurable_id)

