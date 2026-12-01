-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularContactNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:08:14.504164+00:00
-- url     : https://prove2.me/submissions/b78be23b-57c8-42c9-8e80-c0f5028a4560

-- child nn v3: zero_le without arg, 29 lines
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real)
    (s : NNReal) (omega : Omega)
    (h0 : X 0 omega = 0)
    (hBdd : BddAbove ((fun r : NNReal => X r omega) '' Set.Icc 0 s))
    (hContact : X s omega = runningMaximum X s omega) :
    0 ≤ X s omega := by
  have hmem : (X 0 omega) ∈ ((fun r : NNReal => X r omega) '' Set.Icc 0 s) :=
    ⟨0, Set.left_mem_Icc.mpr zero_le, rfl⟩
  rw [h0] at hmem
  have hle : (0 : Real) ≤ runningMaximum X s omega := by
    unfold runningMaximum
    exact le_csSup hBdd hmem
  rw [← hContact] at hle
  exact hle
