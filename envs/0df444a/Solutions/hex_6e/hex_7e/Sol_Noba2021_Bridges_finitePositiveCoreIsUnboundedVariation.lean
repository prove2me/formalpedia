-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:33.062736+00:00
-- url     : https://prove2.me/submissions/241ed011-2ac8-4ee1-a695-667dbd5050eb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Theorems.hex_7f.hex_f3.Thm_Noba2021_Bridges_finitePositiveRestrictionPreservesVariation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : ¬ BV M) (hFin : M.ν (Ioi 0) < ⊤) (S : LevyKhintchineTriple)
    (hS : S.levyMeasure=M.ν.restrict (Iio (0:ℝ))) (hσ : S.gaussianVariance=M.σ2) :
    S.levyMeasure (Ici 0)=0 ∧
      ¬ (S.gaussianVariance=0 ∧
        ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂S.levyMeasure < ⊤) := by
  have hI : Iio (0:ℝ) ∩ {y : ℝ | |y| < 1}=Ioo (-1:ℝ) 0 := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_setOf_eq,mem_Ioo,abs_lt]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.trans zero_lt_one⟩
  have hEq : (S.levyMeasure.restrict (Ioo (-1:ℝ) 0))=S.levyMeasure.restrict {y : ℝ | |y| < 1} := by
    rw [hS,Measure.restrict_restrict measurableSet_Ioo,
      Measure.restrict_restrict (measurableSet_lt measurable_abs measurable_const)]
    congr 1
    calc
      _ = Ioo (-1:ℝ) 0 := inter_eq_left.mpr Ioo_subset_Iio_self
      _ = _ := hI.symm.trans (inter_comm ..)
  refine ⟨?_,?_⟩
  · have H : Ici (0:ℝ)∩Iio (0:ℝ)=∅ := by
      ext t
      simp only [mem_inter_iff,mem_Ici,mem_Iio,mem_empty_iff_false]
      exact ⟨fun h => h.2.not_ge h.1,False.elim⟩
    rw [hS,Measure.restrict_apply measurableSet_Ici,H,measure_empty]
  · rintro ⟨hGa,hInt⟩
    apply hBV
    refine ⟨hσ.symm ▸ hGa,?_⟩
    rw [hEq,hS] at hInt
    have hν : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
    exact (Noba2021.Bridges.finitePositiveRestrictionPreservesVariation M.ν hν hFin).2.mpr hInt
