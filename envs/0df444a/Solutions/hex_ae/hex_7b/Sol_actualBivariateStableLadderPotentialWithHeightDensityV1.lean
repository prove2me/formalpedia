-- Prove2me | solution 1 for actualBivariateStableLadderPotentialWithHeightDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:12:14.305256+00:00
-- url     : https://prove2.me/submissions/2890487c-e15b-4237-b256-cac01bca1bed

import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b))
    (C p : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hPower : ∀ s : ℝ, 0 < s → (κ 0 (s:ℂ)).re = C*s^p) :
    ∃ U : Measure (NNReal × ℝ),
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∃ A : ℝ, 0 < A ∧ U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun z : ℝ => ENNReal.ofReal (A*z^(p-1))) := by
  have hLm (t : NNReal) : Measurable (L t) :=
    (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
  have hMono := hLocal.2.2.2.1.mono (fun _ hw => hw.2.1)
  obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 P X L hX hLm hMono
  refine ⟨U,hU,?_⟩
  have hV (s : ℝ) (hs : 0 < s) : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s*y))
      ∂(U.map Prod.snd)) = (ENNReal.ofReal (C*s^p))⁻¹ := by
    rw [lintegral_map (by fun_prop) measurable_snd]
    have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(s*z.2)))) := by fun_prop
    have hcast : Measurable (fun z : NNReal × ℝ => ((z.1:ℝ),z.2)) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
    have hT := (actualLadderPotentialRealLaplaceOnAnySpaceV1 P X L U hX hLm hMono hU κ hκ 0 s
      le_rfl hs.le).2.2
    simp only [neg_zero,zero_mul,zero_sub,Complex.ofReal_zero] at hT
    rw [lintegral_map hf hcast,hPower s hs] at hT
    simpa only [neg_mul] using hT

  have hD := measureWithStablePowerLaplaceHasRenewalDensityV1 (U.map Prod.snd) C p hC hp hV
  refine ⟨C⁻¹ / Real.Gamma p,div_pos (inv_pos.mpr hC) (Real.Gamma_pos_of_pos hp),?_⟩
  ext B hB
  rw [hD B hB,withDensity_apply _ hB,Measure.restrict_restrict hB]
  apply lintegral_congr
  intro z
  congr 1
  ring
