-- Prove2me | solution 1 for FinancialDerivatives.FD06.generalised_put_time_dependent_pde
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-28T13:25:10.789425+00:00
-- url     : https://prove2.me/submissions/a8cc7939-4fe9-4a59-80bd-a054c8c0f76c

import Mathlib
import Definitions.hex_67.hex_fd.Def_fd06_generalisedCall
import Definitions.hex_57.hex_96.Def_fd06_generalisedPut
import Definitions.hex_df.hex_fe.Def_fd06_standardNormalDensity
import Definitions.hex_c0.hex_5b.Def_fd06_standardNormalCDF
import Definitions.hex_a1.hex_ff.Def_fd06_generalisedD1
import Definitions.hex_ed.hex_07.Def_fd06_generalisedD2
import Definitions.hex_b3.hex_b7.Def_fd06_bsSpatialOperator
import Definitions.hex_ec.hex_8a.Def_fd06_integratedRate
import Definitions.hex_d2.hex_64.Def_fd06_integratedYield
import Definitions.hex_61.hex_5a.Def_fd06_integratedVariance
open FinancialDerivatives.FD06 MeasureTheory ProbabilityTheory

lemma H_putpde_pdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = standardNormalDensity x := by
  simp [gaussianPDFReal, standardNormalDensity, div_eq_inv_mul]

lemma H_putpde_dens_cont : Continuous standardNormalDensity := by
  unfold standardNormalDensity; fun_prop

lemma H_putpde_dens_int : Integrable standardNormalDensity := by
  have : standardNormalDensity = gaussianPDFReal 0 1 := funext fun x => (H_putpde_pdf_eq x).symm
  rw [this]; exact integrable_gaussianPDFReal 0 1

lemma H_putpde_cdf_eq (x : ℝ) : standardNormalCDF x = ∫ t in Set.Iic x, standardNormalDensity t := by
  unfold standardNormalCDF
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun t _ => gaussianPDFReal_nonneg _ _ t))]
  simp_rw [H_putpde_pdf_eq]

lemma H_putpde_cdf_sub (x : ℝ) :
    standardNormalCDF x = standardNormalCDF 0 + ∫ t in (0:ℝ)..x, standardNormalDensity t := by
  rw [H_putpde_cdf_eq, H_putpde_cdf_eq, ← intervalIntegral.integral_Iic_sub_Iic
    H_putpde_dens_int.integrableOn H_putpde_dens_int.integrableOn]
  ring

lemma H_putpde_cdf_hasDerivAt (x : ℝ) :
    HasDerivAt standardNormalCDF (standardNormalDensity x) x := by
  have h : standardNormalCDF = fun y => standardNormalCDF 0 + ∫ t in (0:ℝ)..y, standardNormalDensity t :=
    funext H_putpde_cdf_sub
  rw [h]
  exact ((H_putpde_dens_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

lemma H_putpde_cdf_cont : Continuous standardNormalCDF :=
  continuous_iff_continuousAt.2 fun x => (H_putpde_cdf_hasDerivAt x).continuousAt

lemma H_putpde_key (s k R Q V : ℝ) (hs : 0 < s) (hk : 0 < k) (hV : 0 < V) :
    s * Real.exp (-Q) * standardNormalDensity (generalisedD1 s k R Q V)
      = k * Real.exp (-R) * standardNormalDensity (generalisedD2 s k R Q V) := by
  unfold standardNormalDensity generalisedD2
  set d := generalisedD1 s k R Q V with hd
  have hsq : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have h1 : d * Real.sqrt V = Real.log (s / k) + R - Q + V / 2 := by
    rw [hd, generalisedD1, div_mul_cancel₀ _ hsq.ne']
  have h2 : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  have e : Real.log (s / k) + -Q + -d ^ 2 / 2 = -R + -(d - Real.sqrt V) ^ 2 / 2 := by
    linear_combination (-1) * h1 + (1/2) * h2
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  calc s * Real.exp (-Q) * Real.exp (-d ^ 2 / 2)
      = k * Real.exp (Real.log (s / k) + -Q + -d ^ 2 / 2) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (div_pos hs hk)]; field_simp
    _ = k * Real.exp (-R + -(d - Real.sqrt V) ^ 2 / 2) := by rw [e]
    _ = _ := by rw [Real.exp_add]; ring

/-- master chain rule -/
lemma H_putpde_call_hasDerivAt (s k R Q V : ℝ → ℝ) (u s' k' R' Q' V' : ℝ)
    (hs : HasDerivAt s s' u) (hk : HasDerivAt k k' u) (hR : HasDerivAt R R' u)
    (hQ : HasDerivAt Q Q' u) (hV : HasDerivAt V V' u)
    (hs0 : 0 < s u) (hk0 : 0 < k u) (hV0 : 0 < V u) :
    HasDerivAt (fun x => generalisedCall (s x) (k x) (R x) (Q x) (V x))
      (Real.exp (-Q u) * standardNormalCDF (generalisedD1 (s u) (k u) (R u) (Q u) (V u)) * s'
       - Real.exp (-R u) * standardNormalCDF (generalisedD2 (s u) (k u) (R u) (Q u) (V u)) * k'
       + k u * Real.exp (-R u) * standardNormalCDF (generalisedD2 (s u) (k u) (R u) (Q u) (V u)) * R'
       - s u * Real.exp (-Q u) * standardNormalCDF (generalisedD1 (s u) (k u) (R u) (Q u) (V u)) * Q'
       + s u * Real.exp (-Q u) * standardNormalDensity (generalisedD1 (s u) (k u) (R u) (Q u) (V u))
          * V' / (2 * Real.sqrt (V u))) u := by
  have hsq : 0 < Real.sqrt (V u) := Real.sqrt_pos.2 hV0
  have hsqd : HasDerivAt (fun x => Real.sqrt (V x)) (V' / (2 * Real.sqrt (V u))) u :=
    hV.sqrt hV0.ne'
  have hlog : HasDerivAt (fun x => Real.log (s x / k x)) ((s' * k u - s u * k') / k u ^ 2 / (s u / k u)) u :=
    (hs.div hk hk0.ne').log (div_pos hs0 hk0).ne'
  have hnum := ((hlog.add hR).sub hQ).add (hV.div_const 2)
  have hd1 : HasDerivAt (fun x => generalisedD1 (s x) (k x) (R x) (Q x) (V x)) _ u :=
    hnum.div hsqd hsq.ne'
  have hd2 : HasDerivAt (fun x => generalisedD2 (s x) (k x) (R x) (Q x) (V x)) _ u :=
    hd1.sub hsqd
  have hN1 := (H_putpde_cdf_hasDerivAt (generalisedD1 (s u) (k u) (R u) (Q u) (V u))).comp u hd1
  have hN2 := (H_putpde_cdf_hasDerivAt (generalisedD2 (s u) (k u) (R u) (Q u) (V u))).comp u hd2
  have hE1 : HasDerivAt (fun x => Real.exp (-Q x)) (Real.exp (-Q u) * -Q') u := hQ.neg.exp
  have hE2 : HasDerivAt (fun x => Real.exp (-R x)) (Real.exp (-R u) * -R') u := hR.neg.exp
  have hC := ((hs.mul hE1).mul hN1).sub ((hk.mul hE2).mul hN2)
  unfold generalisedCall
  refine hC.congr_deriv ?_
  have key := H_putpde_key (s u) (k u) (R u) (Q u) (V u) hs0 hk0 hV0
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  set X := ((s' * k u - s u * k') / k u ^ 2 / (s u / k u) + R' - Q' + V' / 2) * Real.sqrt (V u) -
          (Real.log (s u / k u) + R u - Q u + V u / 2) * (V' / (2 * Real.sqrt (V u)))
  linear_combination (X / Real.sqrt (V u) ^ 2 - V' / (2 * Real.sqrt (V u))) * key

open Filter Topology

lemma H_putpde_delta_hasDerivAt (S K R Q V : ℝ) (hS : 0 < S) (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (fun x => generalisedCall x K R Q V)
      (Real.exp (-Q) * standardNormalCDF (generalisedD1 S K R Q V)) S := by
  have h := H_putpde_call_hasDerivAt (fun x => x) (fun _ => K) (fun _ => R) (fun _ => Q) (fun _ => V)
    S 1 0 0 0 0 (hasDerivAt_id' S) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hS hK hV
  refine h.congr_deriv ?_
  simp

lemma H_putpde_gamma_aux (S K R Q V : ℝ) (hS : 0 < S) (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (fun x => Real.exp (-Q) * standardNormalCDF (generalisedD1 x K R Q V))
      (Real.exp (-Q) * standardNormalDensity (generalisedD1 S K R Q V) / (S * Real.sqrt V)) S := by
  have hsq := Real.sqrt_pos.2 hV
  have hd1 : HasDerivAt (fun x => generalisedD1 x K R Q V) ((1 / K) / (S / K) / Real.sqrt V) S := by
    have := (((((hasDerivAt_id' S).div_const K).log (div_pos hS hK).ne').add_const R).sub_const Q
      |>.add_const (V / 2)).div_const (Real.sqrt V)
    exact this
  have := ((H_putpde_cdf_hasDerivAt (generalisedD1 S K R Q V)).comp S hd1).const_mul (Real.exp (-Q))
  refine this.congr_deriv ?_
  field_simp

lemma H_putpde_gamma (S K R Q V : ℝ) (hS : 0 < S) (hK : 0 < K) (hV : 0 < V) :
    deriv (deriv (fun x => generalisedCall x K R Q V)) S
      = Real.exp (-Q) * standardNormalDensity (generalisedD1 S K R Q V) / (S * Real.sqrt V) := by
  have hev : deriv (fun x => generalisedCall x K R Q V) =ᶠ[𝓝 S]
      fun x => Real.exp (-Q) * standardNormalCDF (generalisedD1 x K R Q V) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact (H_putpde_delta_hasDerivAt x K R Q V hx hK hV).deriv
  rw [hev.deriv_eq, (H_putpde_gamma_aux S K R Q V hS hK hV).deriv]

lemma H_putpde_vega_hasDerivAt (S K R Q V : ℝ) (hS : 0 < S) (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (fun v => generalisedCall S K R Q v)
      (S * Real.exp (-Q) * standardNormalDensity (generalisedD1 S K R Q V) / (2 * Real.sqrt V)) V := by
  have h := H_putpde_call_hasDerivAt (fun _ => S) (fun _ => K) (fun _ => R) (fun _ => Q) (fun x => x)
    V 0 0 0 0 1 (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_id' V) hS hK hV
  refine h.congr_deriv ?_
  simp

lemma H_putpde_strike_hasDerivAt (S K R Q V : ℝ) (hS : 0 < S) (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (fun k => generalisedCall S k R Q V)
      (-(Real.exp (-R) * standardNormalCDF (generalisedD2 S K R Q V))) K := by
  have h := H_putpde_call_hasDerivAt (fun _ => S) (fun x => x) (fun _ => R) (fun _ => Q) (fun _ => V)
    K 0 1 0 0 0 (hasDerivAt_const _ _) (hasDerivAt_id' K) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hS hK hV
  refine h.congr_deriv ?_
  simp

lemma H_putpde_cdf_neg (x : ℝ) : standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  let g := fun y => standardNormalCDF (-y) + standardNormalCDF y
  have hg : ∀ y, HasDerivAt g 0 y := by
    intro y
    have h1 := (H_putpde_cdf_hasDerivAt (-y)).comp y (hasDerivAt_neg y)
    have h2 := h1.add (H_putpde_cdf_hasDerivAt y)
    refine h2.congr_deriv ?_
    simp [standardNormalDensity]
  have hc : ∀ y, g y = g 0 := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv) y 0
  have hlim : Tendsto g atTop (𝓝 (0 + 1)) :=
    ((ProbabilityTheory.tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot).add
      (ProbabilityTheory.tendsto_cdf_atTop _)
  have hlim2 : Tendsto g atTop (𝓝 (g 0)) := by
    have : g = fun _ => g 0 := funext hc
    rw [this]; exact tendsto_const_nhds
  have h0 := tendsto_nhds_unique hlim2 hlim
  have hx := hc x
  simp only [g] at hx h0
  linarith

lemma H_putpde_put_eq (s k R Q V : ℝ) : generalisedPut s k R Q V
    = generalisedCall s k R Q V - s * Real.exp (-Q) + k * Real.exp (-R) := by
  unfold generalisedPut generalisedCall
  rw [H_putpde_cdf_neg, H_putpde_cdf_neg]
  ring

lemma H_putpde_int_left (g : ℝ → ℝ) (hg : Continuous g) (t T : ℝ) :
    HasDerivAt (fun u => ∫ x in u..T, g x) (-g t) t := by
  have h : (fun u => ∫ x in u..T, g x) = fun u => -∫ x in T..u, g x := by
    funext u; rw [intervalIntegral.integral_symm]
  rw [h]
  exact (hg.integral_hasStrictDerivAt T t).hasDerivAt.neg

theorem solution (r q σ : ℝ → ℝ) (hr : Continuous r) (hq : Continuous q) (hσ : Continuous σ) (T t S K : ℝ) (hS : 0 < S) (hK : 0 < K) (ht : t < T) (hV : 0 < integratedVariance σ t T) : deriv (fun u => generalisedPut S K (integratedRate r u T) (integratedYield q u T) (integratedVariance σ u T)) t + bsSpatialOperator S (r t) (q t) (σ t) (generalisedPut S K (integratedRate r t T) (integratedYield q t T) (integratedVariance σ t T)) (deriv (fun s => generalisedPut s K (integratedRate r t T) (integratedYield q t T) (integratedVariance σ t T)) S) (deriv (deriv (fun s => generalisedPut s K (integratedRate r t T) (integratedYield q t T) (integratedVariance σ t T))) S) = 0 := by
  have hR : HasDerivAt (fun u => integratedRate r u T) (-r t) t := H_putpde_int_left r hr t T
  have hQ : HasDerivAt (fun u => integratedYield q u T) (-q t) t := H_putpde_int_left q hq t T
  have hVd : HasDerivAt (fun u => integratedVariance σ u T) (-(σ t ^ 2)) t :=
    H_putpde_int_left (fun u => σ u ^ 2) (hσ.pow 2) t T
  have hC : HasDerivAt (fun u => generalisedCall S K (integratedRate r u T) (integratedYield q u T)
      (integratedVariance σ u T)) _ t :=
    H_putpde_call_hasDerivAt (fun _ => S) (fun _ => K) (fun u => integratedRate r u T)
      (fun u => integratedYield q u T) (fun u => integratedVariance σ u T) t 0 0 _ _ _
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) hR hQ hVd hS hK hV
  have hP := (hC.sub (hQ.neg.exp.const_mul S)).add (hR.neg.exp.const_mul K)
  have hPd := (show deriv (fun u => generalisedPut S K (integratedRate r u T) (integratedYield q u T)
      (integratedVariance σ u T)) t = deriv (fun u => generalisedCall S K (integratedRate r u T)
      (integratedYield q u T) (integratedVariance σ u T) - S * Real.exp (-integratedYield q u T)
      + K * Real.exp (-integratedRate r u T)) t by simp only [H_putpde_put_eq]).trans hP.deriv
  simp only [Pi.neg_apply] at hPd
  set R0 := integratedRate r t T
  set Q0 := integratedYield q t T
  set V0 := integratedVariance σ t T
  have hD : ∀ x, 0 < x → HasDerivAt (fun s => generalisedPut s K R0 Q0 V0)
      (Real.exp (-Q0) * standardNormalCDF (generalisedD1 x K R0 Q0 V0) - Real.exp (-Q0)) x := by
    intro x hx
    simp only [H_putpde_put_eq]
    have := ((H_putpde_delta_hasDerivAt x K R0 Q0 V0 hx hK hV).sub
      ((hasDerivAt_id' x).mul_const (Real.exp (-Q0)))).add_const (K * Real.exp (-R0))
    refine this.congr_deriv ?_
    ring
  have hev : deriv (fun s => generalisedPut s K R0 Q0 V0) =ᶠ[𝓝 S]
      fun x => Real.exp (-Q0) * standardNormalCDF (generalisedD1 x K R0 Q0 V0) - Real.exp (-Q0) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact (hD x hx).deriv
  rw [hPd, hev.deriv_eq, ((H_putpde_gamma_aux S K R0 Q0 V0 hS hK hV).sub_const _).deriv,
    (hD S hS).deriv, H_putpde_put_eq]
  have hsq := (Real.sqrt_pos.2 hV).ne'
  unfold bsSpatialOperator generalisedCall
  field_simp
  ring
