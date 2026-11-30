-- Prove2me | solution 1 for Kyprianou.Ch06.onlyCompoundPoissonHasClosedNotOpenRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:46:27.624155+00:00
-- url     : https://prove2.me/submissions/e0eff14c-1e57-434b-bf96-42b6fb0cd4b1

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Theorems.hex_1d.hex_82.Thm_Kyprianou_Ch06_WorkerA_bvNonzeroDriftEntranceClassification
import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_c0.hex_89.Thm_Kyprianou_Ch06_WorkerA_closedOpenRegularityZeroDriftInfinite
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hClosed : IsRegularFor P X 0 (Set.Ici 0))
    (hNotOpen : ¬ IsRegularFor P X 0 (Set.Ioi 0)) :
    IsCompoundPoissonProcess P X := by
  obtain ⟨b, sigma2, nu, hT⟩ := WorkerA.realLevyTripletExists P X hX
  by_cases hBV : sigma2 = 0 ∧
      (∫⁻ z in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |z| ∂nu) < ⊤
  · by_cases hD : b - (∫ z in Set.Ioo (-1 : Real) 1, z ∂nu) = 0
    · by_cases hInf : nu Set.univ = ⊤
      · exact False.elim (hNotOpen ((WorkerA.closedOpenRegularityZeroDriftInfinite
          P X hX b sigma2 nu hT hBV hD hInf).mp hClosed))
      · exact WorkerA.finiteActivityZeroDriftCP P X hX b sigma2 nu hT hBV hD
          (lt_top_iff_ne_top.mpr hInf)
    · have h := WorkerA.bvNonzeroDriftEntranceClassification P X hX b sigma2 nu
        hT hBV hD
      exact False.elim (hNotOpen (h.2.mpr (h.1.mp hClosed)))
  · exact False.elim (hNotOpen
      (WorkerA.positiveRegularityUBV P X hX b sigma2 nu hT hBV))
