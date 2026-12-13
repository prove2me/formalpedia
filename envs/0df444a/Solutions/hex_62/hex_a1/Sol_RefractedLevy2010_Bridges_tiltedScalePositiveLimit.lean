-- Prove2me | solution 1 for RefractedLevy2010.Bridges.tiltedScalePositiveLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:56:51.291266+00:00
-- url     : https://prove2.me/submissions/c282d34b-3dae-45d0-8630-036ee2931bf3

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 < q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L) ∧
      ∀ x : ℝ, Real.exp (-p*x)*W x ≤ L := by
  let F (x : ℝ) := Real.exp (-p*x)*W x
  have hzero : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hp0 : 0 < p := by
    refine lt_of_le_of_ne hp.1.1 fun H => ?_
    exact hq.ne' ((H ▸ hp.1.2 : X.ψ 0 = q).symm.trans hzero)
  have hexp (t : ℝ) (ht : 0 < t) : q*t ≤ p*(X.ψ (p+t)-q) := by
    have hs : 0 < p+t := add_pos hp0 ht
    have hat : p/(p+t)+t/(p+t)=1 := by rw [← add_div,div_self hs.ne']
    have ha := (levy_laplace_exponent_convexOn_nonnegative X).2
      (show p+t ∈ Ici (0 : ℝ) from hs.le) (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      (div_nonneg hp0.le hs.le) (div_nonneg ht.le hs.le) hat
    simp only [smul_eq_mul,hzero,mul_zero,add_zero,div_mul_cancel₀ _ hs.ne'] at ha
    change X.ψ p ≤ _ at ha
    rw [hp.1.2,mul_comm,← mul_div_assoc] at ha
    have hh := (le_div_iff₀ hs).mp ha
    nlinarith
  have hBound (a : ℝ) (ha : 0 ≤ a) : F a ≤ Real.exp 1 * p/q := by
    let t := 1/(a+1)
    let H (x : ℝ) := Real.exp (-(p+t)*x)*W x
    have ht : 0 < t := by dsimp only [t]; positivity
    have hqa : q < X.ψ (p+t) := by nlinarith [hexp t ht,mul_pos hq ht]
    have hLap := hW.2.2.2.2 (p+t) (add_nonneg hp0.le ht.le) hqa
    have hHi : IntegrableOn H (Ioi 0) := by simpa only [H,neg_mul] using hLap.1
    have hHa : IntegrableOn H (Ioi a) := hHi.mono_set (Ioi_subset_Ioi ha)
    have hLH : (∫ x in Ioi a,H x) ≤ (X.ψ (p+t)-q)⁻¹ := by
      have hc : ∫ x in Ioi (0 : ℝ),H x = (X.ψ (p+t)-q)⁻¹ := by
        simpa only [H,neg_mul] using hLap.2
      rw [← hc]
      have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] H := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with x hx
        exact mul_nonneg (Real.exp_pos _).le (hW.2.1 x hx.le)
      exact setIntegral_mono_set hHi hn (Eventually.of_forall (Ioi_subset_Ioi ha))
    have hMono : (∫ x in Ioi a, Real.exp (-t*x)*F a) ≤ ∫ x in Ioi a,H x := by
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (hW.2.1 a ha))) hHa
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with x hx
      have he : Real.exp (-t*x)*F x = H x := by
        dsimp [F,H]
        rw [← mul_assoc,← Real.exp_add]
        congr 2
        ring
      rw [← he]
      exact mul_le_mul_of_nonneg_left (hMon hx.le) (Real.exp_pos _).le
    have hind : (∫ x in Ioi a, Real.exp (-t*x)*F a) = Real.exp (-t*a)/t * F a := by
      rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos ht)]
      ring
    have hineq : Real.exp (-t*a)/t*F a ≤ (X.ψ (p+t)-q)⁻¹ :=
      hind ▸ hMono.trans hLH
    have hflow := mul_le_mul_of_nonneg_right hineq ht.le
    have hflow' : Real.exp (-t*a)*F a ≤ t/(X.ψ (p+t)-q) := by
      have hCancel : Real.exp (-t*a)/t*F a*t = Real.exp (-t*a)*F a := by
        field_simp [ht.ne']
      rw [hCancel,← div_eq_inv_mul] at hflow
      exact hflow
    have hSpan : t/(X.ψ (p+t)-q) ≤ p/q := by
      rw [div_le_div_iff₀ (sub_pos.mpr hqa) hq]
      simpa only [mul_comm t q] using hexp t ht
    have hE : Real.exp (t*a)*Real.exp (-t*a) = 1 := by
      rw [← Real.exp_add,show t*a + -t*a = 0 from by ring,Real.exp_zero]
    have hB := mul_le_mul_of_nonneg_left (hflow'.trans hSpan) (Real.exp_pos (t*a)).le
    rw [← mul_assoc,hE,one_mul] at hB
    have htA : t*a ≤ 1 := by
      dsimp [t]
      rw [one_div,mul_comm,← div_eq_mul_inv,div_le_one (by positivity)]
      linarith
    exact hB.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htA) (div_nonneg hp0.le hq.le))
  have hBA : BddAbove (range F) := ⟨Real.exp 1*p/q,by
    rintro _ ⟨x,rfl⟩
    by_cases hx : 0 ≤ x
    · exact hBound x hx
    · exact (hMon (le_of_not_ge hx)).trans (hBound 0 le_rfl)⟩
  let L := ⨆ x, F x
  have hFL (x : ℝ) : F x ≤ L := le_ciSup hBA x
  have hpF : 0 < F 1 := mul_pos (Real.exp_pos _) (Bridges.scalePositiveOnInterior X hX q hq.le W hW 1 zero_lt_one)
  exact ⟨L,hpF.trans_le (hFL 1),tendsto_atTop_ciSup hMon hBA,hFL⟩
