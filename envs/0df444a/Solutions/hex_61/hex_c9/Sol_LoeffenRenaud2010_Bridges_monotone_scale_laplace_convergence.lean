-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.monotone_scale_laplace_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:12:29.704207+00:00
-- url     : https://prove2.me/submissions/0133a949-c3da-4817-b577-62408532a7f8

import Theorems.hex_b2.hex_42.Thm_LoeffenRenaud2010_Bridges_positive_window_mass_from_laplace_moments
import Theorems.hex_ee.hex_a7.Thm_LoeffenRenaud2010_Bridges_monotone_pointwise_of_weighted_window_limits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (s : ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hCF : ∀ n, ContinuousOn (F n) (Ioi 0))
    (hW : ∀ x > 0, 0 ≤ W x) (hF : ∀ n x, 0 < x → 0 ≤ F n x)
    (hMon : ∀ n, MonotoneOn (F n) (Ioi 0))
    (hIW : IntegrableOn (fun x => Real.exp (-s*x)*W x) (Ioi 0))
    (hIF : ∀ n, IntegrableOn (fun x => Real.exp (-s*x)*F n x) (Ioi 0))
    (hPos : 0 < ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)
    (hL : ∀ k : ℕ, Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*F n x)
         atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*W x))) :
    ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)) := by
  let w : ℝ → ℝ := fun x => Real.exp (-s*x)
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let D := fun (V : ℝ → ℝ) x => ENNReal.ofReal (w x*V x)
  let ν := fun (V : ℝ → ℝ) => m.withDensity (D V)
  have hnn (V : ℝ → ℝ) (hV : ∀ x > 0, 0 ≤ V x) :
    0 ≤ᵐ[m] (fun x => w x*V x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact mul_nonneg (Real.exp_nonneg _) (hV x hx)
  have hMass (V : ℝ → ℝ) (hV : ∀ x > 0, 0 ≤ V x)
      (hVI : IntegrableOn (fun x => w x*V x) (Ioi 0)) :
      ν V univ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), w x*V x) := by
    change m.withDensity (D V) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hVI (hnn V hV)).symm
  let nf : ℕ → FiniteMeasure ℝ := fun n => ⟨ν (F n),
    ⟨(hMass (F n) (hF n) (hIF n)).trans_lt ENNReal.ofReal_lt_top⟩⟩
  let nw : FiniteMeasure ℝ := ⟨ν W,⟨(hMass W hW hIW).trans_lt ENNReal.ofReal_lt_top⟩⟩
  have hNonzero : (nw : Measure ℝ) univ ≠ 0 := by
    change ν W univ ≠ 0
    rw [hMass W hW hIW]
    exact (ENNReal.ofReal_pos.mpr hPos).ne'
  have hAbs (V : ℝ → ℝ) : ν V ≪ m := withDensity_absolutelyContinuous _ _
  have hSupport (V : ℝ → ℝ) : ∀ᵐ x ∂(ν V), 0 ≤ x :=
    (hAbs V).ae_le ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono
      (fun x hx => (mem_Ioi.mp hx).le))
  have hAtom (x : ℝ) (_ : 0 < x) : (nw : Measure ℝ) {x} = 0 := by
    apply hAbs W
    change m {x} = 0
    dsimp [m]
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton x)
  have hVI (V : ℝ → ℝ) (hV : ∀ x > 0, 0 ≤ V x)
      (hVI : IntegrableOn (fun x => w x*V x) (Ioi 0)) (k : ℕ) :
      (∫ x, Real.exp (-((k : ℝ)*x)) ∂ν V) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*V x := by
    change (∫ x, Real.exp (-((k : ℝ)*x)) ∂m.withDensity (D V)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hVI.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    apply integral_congr_ae
    filter_upwards [hnn V hV] with x hx
    dsimp [D]
    rw [ENNReal.toReal_ofReal hx,show -(s+(k : ℝ))*x = -s*x+-((k : ℝ)*x) by ring,Real.exp_add]
    dsimp [w]
    ring
  have hWIN := LoeffenRenaud2010.Bridges.positive_window_mass_from_laplace_moments nf nw hNonzero
    (fun n => hSupport (F n)) (hSupport W) hAtom (fun k => by
      change Tendsto (fun n => ∫ x, Real.exp (-((k : ℝ)*x)) ∂ν (F n)) atTop
        (𝓝 (∫ x, Real.exp (-((k : ℝ)*x)) ∂ν W))
      simp_rw [hVI _ (hF _) (hIF _) k,hVI _ hW hIW k]
      exact hL k)
  have hWindow (V : ℝ → ℝ) (hV : ∀ x > 0, 0 ≤ V x)
      (hVI : IntegrableOn (fun x => w x*V x) (Ioi 0)) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      (ν V).real (Icc a b) = ∫ x in a..b, w x*V x := by
    change (m.withDensity (D V)).real (Icc a b) = _
    have hsub : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
    have hI : IntegrableOn (fun x => w x*V x) (Icc a b) := hVI.mono_set hsub
    have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun x => w x*V x) :=
      (ae_restrict_mem (μ := volume) measurableSet_Icc).mono
        (fun x hx => mul_nonneg (Real.exp_nonneg _) (hV x (hsub hx)))
    have hn' : 0 ≤ ∫ x in Icc a b, w x*V x :=
      setIntegral_nonneg measurableSet_Icc (fun x hx => mul_nonneg (Real.exp_nonneg _) (hV x (hsub hx)))
    rw [measureReal_def,withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub,← ofReal_integral_eq_lintegral_ofReal hI hnn,ENNReal.toReal_ofReal hn',
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab.le]
  apply LoeffenRenaud2010.Bridges.monotone_pointwise_of_weighted_window_limits F W w hC
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun _ _ => Real.exp_pos _) hCF hMon
  intro a b ha hab
  have H := hWIN a b ha hab
  change Tendsto (fun n => (ν (F n)).real (Icc a b)) atTop (𝓝 ((ν W).real (Icc a b))) at H
  simpa only [hWindow _ (hF _) (hIF _) a b ha hab,hWindow _ hW hIW a b ha hab] using H
