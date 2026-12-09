-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawFromExistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:39:58.206816+00:00
-- url     : https://prove2.me/submissions/a6461ec4-a7e1-4972-8850-904a81fe38db

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_ba.hex_2c.Thm_Noba2021_Bridges_actualTripletTargetedAdapterWithChapterEight
import Theorems.hex_a0.hex_92.Thm_Noba2021_Bridges_finitePositiveJumpCoreExponentWithChapterEight
import Theorems.hex_f4.hex_88.Thm_Noba2021_Bridges_independentLevySumCoordinateLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (R : Measure Ξ) [IsProbabilityMeasure R]
    (hfin : M.ν (Ioi 0) < ⊤)
    (J : ℝ≥0 → Ξ → ℝ) (hJ : IsLevyProcess J R) (hJm : ∀ t, Measurable (J t))
    (hJc : ∀ t ξ, charFun (R.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν)))
    (hExists : ∀ (T : LevyKhintchineTriple),
      ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
        letI : MeasurableSpace Λ := mΛ
        ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ),
          IsProbabilityMeasure Q ∧ IsLevyProcess Y Q ∧ (∀ t, Measurable (Y t)) ∧
          ∀ t ξ, charFun (Q.map (Y t)) ξ =
            Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)) :
    ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := mΛ
      ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ) (S : LevyKhintchineTriple), IsProbabilityMeasure Q ∧
        IsLevyProcess Y Q ∧ (∀ t, Measurable (Y t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by
  obtain ⟨hν,hM⟩ := Noba2021.Bridges.actualTripletTargetedAdapterWithChapterEight M
  let T : LevyKhintchineTriple := ⟨M.γ,M.σ2,M.ν,hν⟩
  obtain ⟨S,hSσ,hSν,hSb,hSplit⟩ := Noba2021.Bridges.finitePositiveJumpCoreExponentWithChapterEight T hfin
  obtain ⟨Λ,mΛ,Q,Y,hQP,hY,hYm,hYc⟩ := hExists S
  letI : MeasurableSpace Λ := mΛ
  letI : IsProbabilityMeasure Q := hQP
  refine ⟨Λ,mΛ,Q,Y,S,hQP,hY,hYm,hSν,hSσ,hSb,hYc,?_⟩
  apply Noba2021.Bridges.independentLevySumCoordinateLaw P Q R M.X Y J M.levy hY hJ
    (fun t => (M.adapted t).mono (F.le t) le_rfl) hYm hJm
  intro t ξ
  rw [hYc,hJc,← Complex.exp_add,hM]
  change Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)=_
  rw [hSplit,mul_add]
