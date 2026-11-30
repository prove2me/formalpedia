-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.rawDrawdownOnCadlagPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:10:56.160949+00:00
-- url     : https://prove2.me/submissions/4780b387-0dcb-4a0b-8cce-1cdebc2ee9fa

import Mathlib
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution :
    ∃ G : (NNReal → Real) → NNReal → Real,
      (∀ t, Measurable (fun z => G z t)) ∧
      ∀ (f : NNReal → Real)
        (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
        (hl : ∀ t, ∃ x : Real, Tendsto f (nhdsWithin t (Iio t)) (nhds x))
        (t : NNReal),
        G f t = sSup (f '' Icc 0 t) - f t := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  have hS0 : (0 : NNReal) ∈ S := Set.mem_insert _ _
  let G (z : NNReal → Real) (t : NNReal) :=
    max (⨆ u : {u : NNReal // u ∈ S ∧ u ≤ t}, z u.1) (z t) - z t
  refine ⟨G,?_,?_⟩
  · intro t
    letI : Countable {u : NNReal // u ∈ S ∧ u ≤ t} := (hSc.mono fun u hu => hu.1).to_subtype
    exact ((Measurable.iSup fun u : {u : NNReal // u ∈ S ∧ u ≤ t} =>
      measurable_pi_apply u.1).max (measurable_pi_apply t)).sub (measurable_pi_apply t)
  · intro f hr hl t
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
    have hBound : BddAbove (f '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    unfold G
    rw [Set.image_eq_range]
    exact congrArg (fun a : Real => a - f t)
      (AvramDividend.Classical.dense_timeSup_with_endpoint f hr S hSd hS0 t
        (by simpa [Set.image_eq_range] using hBound)).symm
