-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveJumpCoreExponentWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:38:59.724166+00:00
-- url     : https://prove2.me/submissions/6a52e599-a3fd-4be0-b7fd-d3cbf1f3ede9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_2d.hex_ad.Thm_Noba2021_Bridges_positiveJumpExponentSplit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (T : LevyKhintchineTriple)
    (hfin : T.levyMeasure (Ioi 0) < ⊤) :
    ∃ S : LevyKhintchineTriple,
      S.gaussianVariance=T.gaussianVariance ∧ S.levyMeasure=T.levyMeasure.restrict (Iio (0:ℝ)) ∧
      S.drift=T.drift-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂T.levyMeasure) ∧
      ∀ ξ : ℝ, Kyprianou.Ch01.levyTripleExponent T ξ =
        Kyprianou.Ch01.levyTripleExponent S ξ+
          (∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂T.levyMeasure) := by
  let ν := T.levyMeasure
  let νNeg := ν.restrict (Iio (0:ℝ))
  have hν := T.levyMeasure_isLevyMeasure
  have hn : IsLevyMeasure νNeg := by
    refine ⟨le_antisymm ((Measure.restrict_le_self (s:=Iio (0:ℝ)) {0}).trans (le_of_eq hν.1)) bot_le,?_⟩
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hν.2
  let c (z : ℝ) := if |z|<1 then z else 0
  let S : LevyKhintchineTriple := ⟨T.drift-(∫ z in Ioi (0:ℝ), c z ∂ν),T.gaussianVariance,νNeg,hn⟩
  refine ⟨S,rfl,rfl,rfl,fun ξ => ?_⟩
  have H := Noba2021.Bridges.positiveJumpExponentSplit ν hν hν.1 hfin ξ
  dsimp only at H
  have hc : (∫ z in Ioi (0:ℝ), (if |z|<1 then (z:ℂ) else 0) ∂ν) =
      (((∫ z in Ioi (0:ℝ), c z ∂ν):ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by unfold c; by_cases h : |z|<1 <;> simp [h])
  have he (z : ℝ) : (z:ℂ)*(ξ:ℂ)*Complex.I = Complex.I*((ξ*z:ℝ):ℂ) := by push_cast; ring
  simp_rw [hc,he] at H
  unfold Kyprianou.Ch01.levyTripleExponent
  change _ = Complex.I*((S.drift*ξ:ℝ):ℂ)-
    ((((T.gaussianVariance:ℝ)*ξ^2/2):ℝ):ℂ)+(∫ z, levyCompensatedIntegrand ξ z ∂νNeg)+_
  rw [H]
  dsimp only [S]
  push_cast
  ring
