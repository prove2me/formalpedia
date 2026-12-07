-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.laplace_identity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T05:23:41.364403+00:00
-- url     : https://prove2.me/submissions/a92de532-dbbe-49af-9302-2ec8bb00843c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib
import Theorems.hex_2c.hex_06.Thm_Kyprianou_Ch10_Levy_mirror_mgf_sqrt
import Theorems.hex_ad.hex_25.Thm_Kyprianou_Ch10_Levy_tripletLaplace_eq_psi0

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

-- F4 (laplace_identity): convert F2' + F3 from the Bochner integral over the
-- mirrored marginal mu_t^- to the lintegral over the repackaged law x.
-- The x-shift cancels (path t - x = Y t under law x, since the second
-- component is constantly x), Y agrees with X a.e. at each fixed time (C2),
-- and the lintegral over P of ofReal (exp (-theta * X t)) is the lintegral
-- over mu_t^- of ofReal (exp (theta * .)), which is ofReal of the Bochner
-- integral by ofReal_integral_eq_lintegral_ofReal. F2' evaluates that
-- integral as exp (t * tripletLaplace ...); F3 rewrites tripletLaplace as
-- psi T theta + killing. The conclusion is the target theorem's Laplace
-- conjunct verbatim.
theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    (hνIio : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0)
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω₀ → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (σ : ℝ) (hσ : σ ^ 2 = (T.gaussianVariance : ℝ))
    (Y : ℝ≥0 → Ω₀ → ℝ)
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, Y t =ᵐ[P] X t)
    (Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ))
    (hpath : Xp.path = fun t p => p.2 + Y t p.1)
    (hlaw : Xp.law = fun x => P.map fun ω => (ω, x))
    (x : ℝ) (t θ : Kyprianou.Ch10.Time) :
    (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-((θ : ℝ) * (Xp.path t ω - x)))) ∂ Xp.law x) =
      ENNReal.ofReal
        (Real.exp ((t : ℝ) *
          (Kyprianou.Ch10.Mechanism.psi T θ + (T.killing : ℝ)))) := by
  obtain ⟨hint, hmgf⟩ := Kyprianou.Ch10.Levy.mirror_mgf_sqrt T hν hνm hνIio P X hX
    hChar σ hσ t (θ : ℝ) (NNReal.coe_nonneg θ)
  have hF3 := Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0 T σ hσ θ
  have hlawx : Xp.law x = P.map (fun ω : Ω₀ => (ω, x)) := by rw [hlaw]
  rw [hlawx]
  have hmeas : Measurable (fun p : Ω₀ × ℝ => ENNReal.ofReal
      (Real.exp (-((θ : ℝ) * (Xp.path t p - x))))) := by
    have h1 : Measurable (fun p : Ω₀ × ℝ => Xp.path t p - x) := by
      simp only [hpath]
      exact (measurable_snd.add ((hYmeas t).comp measurable_fst)).sub measurable_const
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((h1.const_mul (θ : ℝ)).neg))
  have hg : Measurable (fun ω : Ω₀ => (ω, x)) := measurable_id.prodMk measurable_const
  rw [MeasureTheory.lintegral_map hmeas hg]
  have hpt : ∀ ω₀ : Ω₀, Xp.path t (ω₀, x) - x = Y t ω₀ := by
    intro ω₀
    rw [show Xp.path t (ω₀, x) = x + Y t ω₀ from
      congrFun (congrFun hpath t) (ω₀, x)]
    exact add_sub_cancel_left _ _
  have hcongr1 : (∫⁻ ω₀, ENNReal.ofReal
        (Real.exp (-((θ : ℝ) * (Xp.path t (ω₀, x) - x)))) ∂P)
      = ∫⁻ ω₀, ENNReal.ofReal (Real.exp (-((θ : ℝ) * Y t ω₀))) ∂P :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun ω₀ => by
      dsimp only; rw [hpt ω₀])
  rw [hcongr1]
  have hcongr2 : (∫⁻ ω₀, ENNReal.ofReal (Real.exp (-((θ : ℝ) * Y t ω₀))) ∂P)
      = ∫⁻ ω₀, ENNReal.ofReal (Real.exp (-((θ : ℝ) * X t ω₀))) ∂P :=
    lintegral_congr_ae ((hYae t).mono fun ω₀ h => by dsimp only; rw [h])
  rw [hcongr2]
  have hfm : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp ((θ : ℝ) * y))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_id.const_mul (θ : ℝ)))
  have hgm : AEMeasurable (fun ω : Ω₀ => -(X t ω)) P := (hX t).neg
  have hstep : (∫⁻ ω₀, ENNReal.ofReal (Real.exp (-((θ : ℝ) * X t ω₀))) ∂P)
      = ∫⁻ y, ENNReal.ofReal (Real.exp ((θ : ℝ) * y))
          ∂(P.map (fun ω => -(X t ω))) := by
    rw [MeasureTheory.lintegral_map' hfm.aemeasurable hgm]
    apply lintegral_congr_ae
    filter_upwards with ω₀
    simp only [mul_neg]
  rw [hstep, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y => Real.exp_nonneg _), hmgf, hF3]
