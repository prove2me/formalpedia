-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.volterra_laplace_affine_from_characteristics
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:20:01.979507+00:00
-- url     : https://prove2.me/submissions/e860f33e-0e1a-43f0-bc8b-485132d84db8

import Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
import Theorems.hex_ec.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_laplace_characteristic_identity
import Theorems.hex_0d.hex_aa.Thm_Kyprianou_Ch10_LampertiRepair_continuous_time_sections_and_uniform_space_derivative
import Theorems.hex_b7.hex_fc.Thm_Kyprianou_Ch10_LampertiRepair_volterra_time_sections_continuous
import Theorems.hex_c1.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_right_laplace_spatial_derivative_uniform_local
import Theorems.hex_17.hex_49.Thm_Kyprianou_Ch10_LampertiRepair_population_moment_uniform_on_positive_strip
import Theorems.hex_19.hex_01.Thm_Kyprianou_Ch10_LampertiRepair_population_moment_lipschitz_in_parameter
import Theorems.hex_7b.hex_9f.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_population_kernel_mean
import Theorems.hex_1f.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_volterra_equation_has_right_time_derivative
import Theorems.hex_4d.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_extended_laplace_integral_positive_parameter_derivative
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (hRight : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (x : ℝ) (ψ : ℝ → ℝ)
    (hVol : ∀ (q : ℝ), 0 < q → ∀ t : Time,
      (∫ w, (expNegMass (Real.toNNReal q) (Y t w)).toReal ∂P) =
        Real.exp (-(q*x)) + ψ q *
          (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w,
            (Y (Real.toNNReal s) w).toReal * Real.exp (-(q*(Y (Real.toNNReal s) w).toReal)) ∂P))
    (q T H : ℝ) (hq : 0 < q) (hT : 0 ≤ T) (hTH : T < H)
    (y : ℝ → ℝ) (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t) :
    (∫ w, (expNegMass (Real.toNNReal q) (Y (Real.toNNReal T) w)).toReal ∂P) =
      Real.exp (-(y T*x)) := by
  let G (q : ℝ) (z : Mass) := z.toReal * Real.exp (-(q*z.toReal))
  let F (t q : ℝ) := ∫ w, (expNegMass (Real.toNNReal q) (Y (Real.toNNReal t) w)).toReal ∂P
  let D (t q : ℝ) := -(∫ w, G q (Y (Real.toNNReal t) w) ∂P)
  have hM (t : Time) : Measurable (Y t) :=
    hY.comp (measurable_const.prodMk measurable_id)
  have hG (q : ℝ) (h : 0 < q) : Continuous (G q) ∧ ∃ B : ℝ, ∀ z, ‖G q z‖ ≤ B := by
    simpa only [one_mul,G] using Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded 1 q h
  have hDQ (t q : ℝ) (hq : 0 < q) : HasDerivAt (F t) (D t q) q := by
    have H := Kyprianou.Ch10.LampertiRepair.extended_laplace_integral_positive_parameter_derivative P (Y t.toNNReal) (hM _) q hq
    have he (z : Mass) : z.toReal * (expNegMass (Real.toNNReal q) z).toReal = G q z := by
      by_cases hz : z = ⊤
      · simp [G,hz,expNegMass]
      simp only [G,expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _),
        Real.coe_toNNReal _ hq.le]
    simpa only [F,D,he] using H
  have hDt (t : ℝ) (ht : 0 ≤ t) (q : ℝ) (hq : 0 < q) :
      HasDerivWithinAt (fun s => F s q) (-(ψ q * D t q)) (Ici t) t := by
    obtain ⟨hc,B,hB⟩ := hG q hq
    have H := Kyprianou.Ch10.LampertiRepair.volterra_equation_has_right_time_derivative P Y hY hRight (fun z => (expNegMass (Real.toNNReal q) z).toReal)
      (G q) hc B hB (Real.exp (-(q*x))) (ψ q) (hVol q hq) t ht
    simpa only [F,D,mul_neg,neg_neg] using H
  have hDR (t q : ℝ) (hq : 0 < q) : ContinuousWithinAt (fun s => D s q) (Ici t) t := by
    obtain ⟨hc,B,hB⟩ := hG q hq
    exact (Kyprianou.Ch10.LampertiRepair.right_continuous_population_kernel_mean P Y hM hRight (G q) hc B hB t).neg
  have hDL (d : ℝ) (hd : 0 < d) :
      ∃ K ≥ 0, ∀ (s a b : ℝ), d ≤ a → d ≤ b → ‖D s a-D s b‖ ≤ K*‖a-b‖ := by
    refine ⟨((d/2)⁻¹)^2,sq_nonneg _,?_⟩
    intro s a b ha hb
    have H := Kyprianou.Ch10.LampertiRepair.population_moment_lipschitz_in_parameter P (Y s.toNNReal) (hM _) d a b hd ha hb
    change ‖-(∫ w, G a (Y s.toNNReal w) ∂P) - -(∫ w, G b (Y s.toNNReal w) ∂P)‖ ≤ _
    rw [neg_sub_neg]
    simpa only [G,norm_sub_rev a b] using H
  have hLoc (t : ℝ) (ht : 0 ≤ t) (q : ℝ) (hq : 0 < q) :
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
        ∀ z : ℝ, ‖z-q‖ < δ → HasDerivAt (F s) (D s z) z ∧ ‖D s z-D t q‖ < ε :=
    Kyprianou.Ch10.LampertiRepair.right_laplace_spatial_derivative_uniform_local F D t q ht hq (fun s _ z hz => hDQ s z hz) (hDR t q hq) hDL
  have hTime (q : ℝ) (hq : 0 < q) : ContinuousOn (fun s => F s q) (Icc 0 T) := by
    obtain ⟨hc,B,hB⟩ := hG q hq
    exact Kyprianou.Ch10.LampertiRepair.volterra_time_sections_continuous P Y hY (fun z => (expNegMass (Real.toNNReal q) z).toReal)
      (G q) hc B hB (Real.exp (-(q*x))) (ψ q) T (hVol q hq)
  let p (s : ℝ) := y (T-s)
  have hMaps : MapsTo (fun s : ℝ => T-s) (Icc 0 T) (Icc 0 H) :=
    fun s hs => ⟨sub_nonneg.mpr hs.2,(sub_le_self T hs.1).trans hTH.le⟩
  have hCY : ContinuousOn y (Icc 0 H) := fun s hs => (hy s hs).2.continuousWithinAt
  have hCX : ContinuousOn (fun s : ℝ => T-s) (Icc 0 T) := (continuous_const.sub continuous_id).continuousOn
  have hP : ContinuousOn p (Icc 0 T) := hCY.comp hCX hMaps
  have hCont : ContinuousOn (fun s => F s (y (T-s))) (Icc 0 T) := by
    refine Kyprianou.Ch10.LampertiRepair.continuous_time_sections_and_uniform_space_derivative F D p T hP (fun s hs => (hy _ (hMaps hs)).1)
      hTime (fun s _ q hq => hDQ s q hq) ?_
    intro d hd
    refine ⟨d⁻¹,inv_nonneg.mpr hd.le,?_⟩
    intro s _ z hzd
    simpa only [D,G,norm_neg] using Kyprianou.Ch10.LampertiRepair.population_moment_uniform_on_positive_strip P (Y s.toNNReal) (hM _) d z hd hzd
  have h := Kyprianou.Ch10.LampertiRepair.laplace_characteristic_identity F D ψ y q T H hT hTH hy0 hy hDt hLoc hCont
  have h0 := hVol (y T) (hy T ⟨hT,hTH.le⟩).1 0
  have hz : F 0 (y T) = Real.exp (-(y T*x)) := by
    simpa [F] using h0
  exact h.trans hz
