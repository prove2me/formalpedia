-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedCanonicalTailLifetimeV4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:34:18.916527+00:00
-- url     : https://prove2.me/submissions/d2debf3b-f609-44eb-9163-0c91cf5f9a10

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_04.hex_2e.Thm_shiftedTailInverseClockLevelV4
import Theorems.hex_ce.hex_06.Thm_shiftedTailLocalTimeSupV4
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P,
      Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      (canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w)).1 =
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)) := by
  classical
  obtain ⟨_, _, _, hPath, _, _, _, _⟩ := hLocal
  filter_upwards [hRegular, hPath] with w hReg hPath hFinite
  let T := (excursionInverseClockV2 L s w).untopD 0
  have hLevel := shiftedTailInverseClockLevelV4 L s w hReg.1 hPath.2.1 hReg.2 hFinite
  have hSup := shiftedTailLocalTimeSupV4 L s T w hPath.2.1 hLevel.1 hLevel.2.1 hLevel.2.2
  simpa [canonicalStateFromTripleV3, ShiftedLocalTimeTriple, T, hFinite] using hSup
