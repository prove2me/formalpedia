-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_population_finite_horizon_survival_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:49:17.812551+00:00
-- url     : https://prove2.me/submissions/e5b0f223-6222-427a-a368-d963266effab

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_60.hex_90.Thm_Kyprianou_Ch10_Grey_cumulant_right_derivative_at_zero
import Theorems.hex_ca.hex_ac.Thm_Kyprianou_Ch10_Grey_survival_to_fixed_time_is_positive_population
import Theorems.hex_7a.hex_c4.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_zero_law
import Theorems.hex_19.hex_54.Thm_Kyprianou_Ch10_Grey_population_future_survival_from_past
import Theorems.hex_32.hex_4a.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_at_infinity
import Theorems.hex_e8.hex_eb.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_semigroup
import Theorems.hex_e9.hex_c4.Thm_Kyprianou_Ch10_Grey_population_conditioning_ratio_limit_from_entrance_cumulant
import Theorems.hex_e1.hex_0d.Thm_Kyprianou_Ch10_Bridges_normalized_clock_deficit
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (conditional extinction populationDensity)
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hGrey : GreyAtInfinity T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t : Time) (hx : 0 < x) (A : Set Ω) (hA : MeasurableSet[naturalPast Y t] A) :
    Tendsto (fun s : Time => conditional (Y.law x) A {w | (t : Mass)+(s : Mass) < extinction Y w})
      atTop (nhds (∫⁻ w in A, populationDensity Y ρ x t w ∂Y.law x)) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let p := fun s : Time => Y.law 1 {w | Y.process s w = 0}
  let v := fun s : Time => Real.toNNReal (-Real.log (p s).toReal)
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let c := Real.exp (-ρ * (t : ℝ))
  have hc : 0 < c := Real.exp_pos _
  have cons := conservative_of_finite_right_slope Y T hY hk ρ hρ
  have hI := (actual_population_first_moment Y T hY hk ρ hρ hn x t hx).1
  obtain ⟨hv,hp⟩ := population_entrance_cumulant_at_infinity Y T hM hCd hY hk hg hGrey ρ hρ hn
  obtain ⟨u,hu,hLap⟩ := hY
  let φ := fun q : Time => Real.toNNReal (u (t : ℝ) q)
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hψ (θ : Time) : 0 ≤ Mechanism.psi T θ := by
    by_contra! h
    have hp' : 0 < θ := by
      by_contra! H
      rw [le_antisymm H zero_le,h0] at h
      exact (lt_irrefl _ h)
    obtain ⟨r,hr,hneg⟩ := (supercritical_iff_negative_mechanism_value T hk).mpr ⟨θ,hp',h⟩
    rw [tendsto_nhds_unique hr hρ] at hneg
    exact hneg.not_ge (EReal.coe_nonneg.mpr hn)
  have hφco (q : Time) : (φ q : ℝ) = u (t : ℝ) q := Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg q).1
  have hsl : Tendsto (fun q : Time => (φ q : ℝ)/(q : ℝ)) l (nhds c) := by
    simp only [hφco]
    exact cumulant_right_derivative_at_zero T u hu hψ h0 ρ hρ _ t.coe_nonneg
  have hq0 : Tendsto (fun q : Time => (q : ℝ)) l (nhds 0) := by
    simpa using NNReal.continuous_coe.continuousAt (x := (0 : Time)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ0 : Tendsto φ l (nhds 0) := by
    apply NNReal.tendsto_coe.1
    rw [NNReal.coe_zero]
    have H := hsl.mul hq0
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : (0 : Time) < q)
    exact div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
  have hφp : ∀ᶠ q : Time in l, φ q ∈ Ioi (0 : Time) := by
    filter_upwards [hsl.eventually (Ioi_mem_nhds hc),self_mem_nhdsWithin] with q hq (hq0 : (0 : Time) < q)
    have hv' : 0 < (φ q : ℝ) := by
      by_contra! h
      exact hq.not_ge (div_nonpos_of_nonpos_of_nonneg h (by exact_mod_cast hq0.le))
    exact_mod_cast hv'
  have hφ : Tendsto φ l l := tendsto_nhdsWithin_iff.mpr ⟨hφ0,hφp⟩
  let Z := fun w => (Y.process t w).toNNReal
  have hZm : Measurable Z := (Y.measurable_coordinate t).ennreal_toNNReal
  have hfin : ∀ᵐ w ∂P, Y.process t w ≠ ⊤ := by
    apply (prob_compl_eq_zero_iff ((measurableSet_eq_fun (Y.measurable_coordinate t) measurable_const).compl)).mpr
    exact cons x t
  let N := fun s : Time => ∫ w in A, 1 - Real.exp (-((v s : ℝ)*(Z w : ℝ))) ∂P
  let D := fun s : Time => 1 - Real.exp (-((φ (v s) : ℝ)*(x : ℝ)))
  have HL : Tendsto (fun s => N s / D s) atTop
    (nhds (c⁻¹ * (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P))) :=
    population_conditioning_ratio_limit_from_entrance_cumulant P Z hZm hI A x hx v φ c hc hv hφ hsl
  have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp HL
  have hc' : c⁻¹ = Real.exp (ρ*(t : ℝ)) := by
    dsimp only [c]
    rw [← Real.exp_neg,← neg_mul,neg_neg]
  have hTarget : (∫⁻ w in A, populationDensity Y ρ x t w ∂P) =
      ENNReal.ofReal (c⁻¹ * (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P)) := by
    rw [← integral_const_mul]
    change (∫⁻ w in A, populationDensity Y ρ x t w ∂P) =
      ENNReal.ofReal (∫ w in A, c⁻¹ * ((Y.process t w).toReal / (x : ℝ)) ∂P)
    rw [ofReal_integral_eq_lintegral_ofReal
        ((hI.div_const _).const_mul _).restrict
        (Eventually.of_forall fun w => mul_nonneg (inv_nonneg.mpr hc.le)
         (div_nonneg (Z w).coe_nonneg x.coe_nonneg))]
    apply lintegral_congr
    intro w
    simp [populationDensity,hc',Z,mul_div_assoc]
  rw [← hTarget] at H
  refine H.congr' ?_
  obtain ⟨r,hr⟩ := eventually_atTop.1 hp
  have hp' : ∀ᶠ s : Time in atTop, 0 < p s ∧ 0 < p (t+s) :=
    (eventually_ge_atTop r).mono fun s hs => ⟨hr s hs,hr _ (hs.trans (le_add_of_nonneg_left zero_le))⟩
  filter_upwards [hp',eventually_ge_atTop (1 : Time),(hφ.comp hv).eventually self_mem_nhdsWithin] with s hs hs1 (hsφ : 0 < φ (v s))
  have hspos : 0 < t+s := zero_lt_one.trans_le (hs1.trans (le_add_of_nonneg_left zero_le))
  have hEv : {w | (t : Mass)+(s : Mass) < extinction Y w} =ᵐ[P] {w | Y.process (t+s) w ≠ 0} := by
    filter_upwards [survival_to_fixed_time_is_positive_population Y T hM hCd ⟨u,hu,hLap⟩ x (t+s) hspos] with w hw
    apply propext
    change ((t : Mass) + (s : Mass) < Kyprianou.Ch10.StageD.extinction Y w) ↔ Y.process (t+s) w ≠ 0
    simpa only [ENNReal.coe_add] using hw
  have hnum : P (A ∩ {w | Y.process (t+s) w ≠ 0}) = ENNReal.ofReal (N s) := by
    rw [population_future_survival_from_past Y T hM ⟨u,hu,hLap⟩ x t s A hA hs.1]
    have he : ∫⁻ w in A, 1 - expNegMass (v s) (Y.process t w) ∂P =
      ∫⁻ w in A, 1 - expNegMass (v s) ((Z w : Time) : Mass) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hfin] with w hw
      rw [show ((Z w : Time) : Mass) = Y.process t w from ENNReal.coe_toNNReal hw]
    rw [he]
    obtain ⟨h1,h2⟩ := Kyprianou.Ch10.Bridges.normalized_clock_deficit (P.restrict A) Z hZm (v s) 1 zero_lt_one
    simpa only [div_one,ENNReal.ofReal_one] using h1.symm.trans h2
  have hden : P {w | Y.process (t+s) w ≠ 0} = ENNReal.ofReal (D s) := by
    have hB : MeasurableSet {w | Y.process (t+s) w = 0} :=
      measurableSet_eq_fun (Y.measurable_coordinate _) measurable_const
    have hP : P {w | Y.process (t+s) w ≠ 0} = 1 - P {w | Y.process (t+s) w = 0} := by
      change P {w | Y.process (t+s) w = 0}ᶜ = _
      rw [measure_compl hB (measure_ne_top _ _),measure_univ]
    rw [hP,population_entrance_cumulant_zero_law Y T ⟨u,hu,hLap⟩ (t+s) hs.2 x]
    change 1 - ENNReal.ofReal (Real.exp (-((v (t+s) : ℝ) * (x : ℝ)))) = ENNReal.ofReal (D s)
    have he : v (t+s) = φ (v s) := population_entrance_cumulant_semigroup Y T hM u hu hLap t s hs.1
    rw [he]
    dsimp only [D]
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
  have hδ : 0 < D s := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos (by exact_mod_cast hsφ) (by exact_mod_cast hx))))
  have h1 : P (A ∩ {w | (t : Mass)+(s : Mass) < extinction Y w}) =
      P (A ∩ {w | Y.process (t+s) w ≠ 0}) := by
    apply measure_congr
    filter_upwards [hEv] with w hw
    exact propext (and_congr Iff.rfl (Iff.of_eq hw))
  change ENNReal.ofReal (N s / D s) =
      conditional P A {w | (t : Mass)+(s : Mass) < extinction Y w}
  rw [conditional,h1,measure_congr hEv,hnum,hden,ENNReal.ofReal_div_of_pos hδ]
