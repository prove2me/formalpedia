-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_population_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:56:37.413966+00:00
-- url     : https://prove2.me/submissions/0f568fbf-c2e8-4fbf-887f-3b0904019dbc

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
import Theorems.hex_60.hex_90.Thm_Kyprianou_Ch10_Grey_cumulant_right_derivative_at_zero
import Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Grey_normalized_laplace_deficit_from_cumulant_slope
import Theorems.hex_41.hex_a4.Thm_Kyprianou_Ch10_Grey_laplace_deficit_determines_first_moment
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t : Time) (hx : 0 < x) :
    Integrable (fun w => (Y.process t w).toReal) (Y.law x) ∧
      (∫ w, (Y.process t w).toReal ∂Y.law x) = (x : ℝ) * Real.exp (-ρ * (t : ℝ)) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  have hCons := Kyprianou.Ch10.Grey.conservative_of_finite_right_slope Y T hT hk ρ hρ
  obtain ⟨u,hu,hL⟩ := hT
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hψ (θ : Time) : 0 ≤ Mechanism.psi T θ := by
    by_contra! h
    have hp : 0 < θ := by
      by_contra! H
      rw [le_antisymm H zero_le,h0] at h
      exact (lt_irrefl _ h)
    obtain ⟨s,hs,hsn⟩ := (Kyprianou.Ch10.Grey.supercritical_iff_negative_mechanism_value T hk).mpr
      ⟨θ,hp,h⟩
    have e : s = (ρ : EReal) := tendsto_nhds_unique hs hρ
    rw [e] at hsn
    exact hsn.not_ge (EReal.coe_nonneg.mpr hn)
  let φ := fun q : Time => Real.toNNReal (u (t : ℝ) q)
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let m := Real.exp (-ρ * (t : ℝ))
  have hco (q : Time) : (φ q : ℝ) = u (t : ℝ) q :=
    Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg q).1
  have hs : Tendsto (fun q : Time => (φ q : ℝ) / (q : ℝ)) l (nhds m) := by
    simp only [hco]
    exact Kyprianou.Ch10.Grey.cumulant_right_derivative_at_zero T u hu hψ h0 ρ hρ (t : ℝ) t.coe_nonneg
  have hq0 : Tendsto (fun q : Time => (q : ℝ)) l (nhds 0) := by
    simpa using NNReal.continuous_coe.continuousAt (x := (0 : Time)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ0 : Tendsto φ l (nhds 0) := by
    apply NNReal.tendsto_coe.1
    rw [NNReal.coe_zero]
    have H := hs.mul hq0
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : (0 : Time) < q)
    exact div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
  have hφp : ∀ᶠ q : Time in l, φ q ∈ Ioi (0 : Time) := by
    have hm : 0 < m := Real.exp_pos _
    filter_upwards [hs.eventually (Ioi_mem_nhds hm),self_mem_nhdsWithin] with q hq (hq0 : (0 : Time) < q)
    have hv : 0 < (φ q : ℝ) := by
      by_contra! hz
      exact hq.not_ge (div_nonpos_of_nonpos_of_nonneg hz (by exact_mod_cast hq0.le))
    exact_mod_cast hv
  have hφ : Tendsto φ l l := tendsto_nhdsWithin_iff.mpr ⟨hφ0,hφp⟩
  have hN := Kyprianou.Ch10.Grey.normalized_laplace_deficit_from_cumulant_slope x hx φ m hφ hs
  let Z := fun w => (Y.process t w).toNNReal
  have hZm : Measurable Z := (Y.measurable_coordinate t).ennreal_toNNReal
  have hfin : ∀ᵐ w ∂P, Y.process t w ≠ ⊤ := by
    apply (prob_compl_eq_zero_iff ((measurableSet_eq_fun (Y.measurable_coordinate t) measurable_const).compl)).mpr
    exact hCons x t
  have hmom (q : Time) : (∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) =
      Real.exp (-((φ q : ℝ) * (x : ℝ))) := by
    have hg : Integrable (fun w => Real.exp (-((q : ℝ) * (Z w : ℝ)))) P := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact ((Real.continuous_exp.measurable).comp
          (((NNReal.continuous_coe.measurable.comp hZm).const_mul (q : ℝ)).neg)).aestronglyMeasurable
      · exact Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg (Z w).coe_nonneg))
    have H : ENNReal.ofReal (∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) = laplace Y x t q := by
      rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      unfold laplace
      apply lintegral_congr_ae
      filter_upwards [hfin] with w hw
      simp only [expNegMass,hw,if_false]
      rfl
    rw [hL] at H
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal] at H
    change ENNReal.ofReal (∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) =
      ENNReal.ofReal (Real.exp (-((φ q : ℝ) * (x : ℝ)))) at H
    have hJ := congrArg ENNReal.toReal H
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hJ
    exact hJ
  have hlim : Tendsto (fun q : Time => (1 - ∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) /
      (1 - Real.exp (-((q : ℝ) * (x : ℝ))))) l (nhds m) := by
    simp_rw [hmom]
    exact hN
  exact Kyprianou.Ch10.Grey.laplace_deficit_determines_first_moment P Z hZm x hx m hlim
