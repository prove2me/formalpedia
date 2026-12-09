-- Prove2me | solution 1 for Noba2021.Bridges.bvActualResidualDriftSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:26.502456+00:00
-- url     : https://prove2.me/submissions/01f3ed6f-6d7b-41ca-8723-9f17237fb775

import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_9c.hex_01.Thm_Kyprianou_Ch02_levyActualCompactJumpAbsoluteSummabilityV1
import Theorems.hex_d6.hex_64.Thm_Kyprianou_Ch02_levyActualResidualLinearDriftAfterJumpsV1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
    ∃ drift : ℝ, ∀ᵐ ω ∂P,
      (∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |J ω s|)) ∧
      ∀ T : ℝ≥0, M.X T ω=drift*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,J ω s := by
  obtain ⟨hν,hEq⟩ := Noba2021.Bridges.actualTripletAdapter M
  have hν' := (Noba2021.Bridges.bvUncompensatedMarginalChar M hBV hBig).1
  have hfv : Integrable (fun z : ℝ => min 1 |z|) M.ν := by
    refine hν'.mono' (by fun_prop) (Eventually.of_forall (fun z => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_right ..
  have hψ (t : ℝ≥0) (ξ : ℝ) :
      charFun (P.map (M.X t)) ξ = Complex.exp
        (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent ⟨-(-M.γ),(0:ℝ≥0)^2,M.ν,hν⟩ ξ) := by
    simp only [neg_neg,zero_pow (by decide : (2:ℕ)≠0)]
    simpa only [hBV.1] using hEq t ξ
  have hSum := Kyprianou.Ch02.levyActualCompactJumpAbsoluteSummabilityV1
    (-M.γ) 0 M.ν hν P M.X M.levy hψ hfv
  obtain ⟨drift,hD⟩ := Kyprianou.Ch02.levyActualResidualLinearDriftAfterJumpsV1
    (-M.γ) 0 M.ν hν P M.X M.levy hψ ⟨rfl,hfv⟩ hSum
  exact ⟨drift,hSum.and hD⟩
