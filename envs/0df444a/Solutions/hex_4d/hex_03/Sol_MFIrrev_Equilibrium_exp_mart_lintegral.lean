-- Prove2me | solution 1 for MFIrrev.Equilibrium.exp_mart_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:07.063969+00:00
-- url     : https://prove2.me/submissions/73ab70fd-ec8e-4f3b-9029-bff7e2664e50

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevEML
open MFIrrev.Equilibrium

theorem eml_main (m : Params)
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) {u T : ℝ≥0} (huT : u ≤ T) (U : Ω → ℝ≥0∞) (hU : Measurable[S.ℱ u] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M T ω - q ^ 2 / 2 * sigSqInt m S T ω)) ∂P =
      ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M u ω - q ^ 2 / 2 * sigSqInt m S u ω)) ∂P := by
  have : IsProbabilityMeasure P := hS.1
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ, Z = fun t ω => Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) :=
    ⟨_, rfl⟩
  have hmart : Martingale Z S.ℱ P := hZ ▸ ito_exp_martingale m P S hS q
  have hZT : ∀ ω, Real.exp (q * S.M T ω - q ^ 2 / 2 * sigSqInt m S T ω) = Z T ω := fun ω => by rw [hZ]
  have hZu : ∀ ω, Real.exp (q * S.M u ω - q ^ 2 / 2 * sigSqInt m S u ω) = Z u ω := fun ω => by rw [hZ]
  simp_rw [hZT, hZu]
  have hmeas : ∀ t, Measurable fun ω => ENNReal.ofReal (Z t ω) := fun t =>
    ((hmart.1 t).measurable.mono (S.ℱ.le t) le_rfl).ennreal_ofReal
  have hpos : ∀ t ω, 0 ≤ Z t ω := fun t ω => by rw [hZ]; exact (Real.exp_pos _).le
  -- set version
  have hset : ∀ s, MeasurableSet[S.ℱ u] s →
      ∫⁻ ω in s, ENNReal.ofReal (Z T ω) ∂P = ∫⁻ ω in s, ENNReal.ofReal (Z u ω) ∂P := by
    intro s hs
    have h1 := hmart.setIntegral_eq huT hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hmart.integrable T).integrableOn
        (Eventually.of_forall (hpos T)),
      ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable u).integrableOn
        (Eventually.of_forall (hpos u)), h1]
  refine @Measurable.ennreal_induction Ω (S.ℱ u)
    (fun f => ∫⁻ ω, f ω * ENNReal.ofReal (Z T ω) ∂P = ∫⁻ ω, f ω * ENNReal.ofReal (Z u ω) ∂P)
    ?_ ?_ ?_ U hU
  · intro c s hs
    have hs' : MeasurableSet s := S.ℱ.le u s hs
    have e : ∀ t, (fun ω => s.indicator (fun _ => c) ω * ENNReal.ofReal (Z t ω)) =
        s.indicator (fun ω => c * ENNReal.ofReal (Z t ω)) := fun t => by
      funext ω; by_cases h : ω ∈ s <;> simp [h]
    rw [e T, e u, lintegral_indicator hs', lintegral_indicator hs',
      lintegral_const_mul _ (hmeas T), lintegral_const_mul _ (hmeas u), hset s hs]
  · intro f g _ hf hg hfe hge
    have hf' : Measurable f := hf.mono (S.ℱ.le u) le_rfl
    have hg' : Measurable g := hg.mono (S.ℱ.le u) le_rfl
    simp only [Pi.add_apply, add_mul]
    have h1 : Measurable fun ω => f ω * ENNReal.ofReal (Z T ω) := hf'.mul (hmeas T)
    have h2 : Measurable fun ω => f ω * ENNReal.ofReal (Z u ω) := hf'.mul (hmeas u)
    rw [lintegral_add_left h1, lintegral_add_left h2, hfe, hge]
  · intro f hf hmono hfe
    have hf' : ∀ n, Measurable (f n) := fun n => (hf n).mono (S.ℱ.le u) le_rfl
    simp only [ENNReal.iSup_mul]
    have hm : ∀ t, ∀ n, Measurable fun ω => f n ω * ENNReal.ofReal (Z t ω) := fun t n =>
      (hf' n).mul (hmeas t)
    have hmo : ∀ t, Monotone fun n ω => f n ω * ENNReal.ofReal (Z t ω) := fun t i j hij ω =>
      mul_le_mul' (hmono hij ω) le_rfl
    rw [lintegral_iSup (hm T) (hmo T), lintegral_iSup (hm u) (hmo u)]
    -- hfe already in beta normal form
    simp_rw [hfe]

end MFIrrevEML

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) {u T : ℝ≥0} (huT : u ≤ T) (U : Ω → ℝ≥0∞) (hU : Measurable[S.ℱ u] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M T ω - q ^ 2 / 2 * sigSqInt m S T ω)) ∂P =
      ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M u ω - q ^ 2 / 2 * sigSqInt m S u ω)) ∂P :=
  MFIrrevEML.eml_main m P S hS q huT U hU
