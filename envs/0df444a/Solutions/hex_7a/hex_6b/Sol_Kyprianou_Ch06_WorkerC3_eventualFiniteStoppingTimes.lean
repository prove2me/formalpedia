-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.eventualFiniteStoppingTimes
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:41:35.939807+00:00
-- url     : https://prove2.me/submissions/f067b9a8-614b-4540-b630-c2d1c9f860f7

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.OrderClosed
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false



theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (T : Omega → WithTop NNReal) (R : Nat → Omega → WithTop NNReal)
    (hLe : ∀ᵐ w ∂P, ∀ n, T w ≤ R n w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (nhds (T w))) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (R n w ≠ ⊤ ↔ T w ≠ ⊤) := by
  filter_upwards [hLe, hLim] with w h1 h2
  by_cases hT : T w = ⊤
  · refine Eventually.of_forall fun n => ?_
    have : R n w = ⊤ := top_le_iff.mp (hT ▸ h1 n)
    simp [this, hT]
  · have hmem : Iio (⊤ : WithTop NNReal) ∈ nhds (T w) :=
      isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hT)
    filter_upwards [h2 hmem] with n hn
    exact ⟨fun _ => hT, fun _ => ne_of_lt hn⟩
