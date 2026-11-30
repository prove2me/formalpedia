-- Prove2me | solution 1 for ModularCurve.qExpansion_discriminant_eq_X_mul_tprod
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:12.280726+00:00
-- url     : https://prove2.me/submissions/3573c225-a393-504e-a31d-98408b63aabf

import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_qExpansion_discriminant_eq_X_mul_tprod

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Complex Filter Topology
open scoped MatrixGroups PowerSeries.WithPiTopology

local notation "𝕢" => Function.Periodic.qParam

namespace ModularCurve

open Polynomial in

private def truncPoly (N : ℕ) : ℂ[X] := ∏ n ∈ Finset.range N, (1 - Polynomial.X ^ (n + 1)) ^ 24

private def etaPow : PowerSeries ℂ := ∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1)) ^ 24

private def gfun (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24

private lemma multipliable_factor_pow :
    Multipliable fun n : ℕ => ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24 :=
  (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ).pow 24

private lemma coeff_mul_factor_eq {m n : ℕ} (hmn : m < n + 1) (Q : PowerSeries ℂ) :
    PowerSeries.coeff m (Q * ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m Q := by

  obtain ⟨R, hR⟩ : PowerSeries.X ^ (n + 1) ∣
      ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24 - 1 := by
    have h := sub_dvd_pow_sub_pow ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) 1 24
    rw [one_pow, sub_sub_cancel_left] at h
    exact neg_dvd.mp h
  replace hR : ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24 =
      1 + PowerSeries.X ^ (n + 1) * R := by
    rw [← hR]; ring
  rw [hR, mul_add, mul_one, map_add, ← mul_assoc, mul_comm Q, mul_assoc,
    PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hmn), add_zero]

private lemma coeff_trunc_eq_coeff_etaPow (m : ℕ) {N : ℕ} (hN : m < N) :
    PowerSeries.coeff m (∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m etaPow := by

  have hlim : Tendsto (fun N => PowerSeries.coeff m
      (∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24)) atTop
      (𝓝 (PowerSeries.coeff m etaPow)) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℂ m).tendsto _).comp
      multipliable_factor_pow.hasProd.tendsto_prod_nat

  have hconst : ∀ N', m < N' → ∀ N, N' ≤ N →
      PowerSeries.coeff m (∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m (∏ n ∈ Finset.range N', ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) := by
    intro N' hN' N hle
    induction N, hle using Nat.le_induction with
    | base => rfl
    | succ N hle ih => rw [Finset.prod_range_succ, coeff_mul_factor_eq (by omega), ih]
  have hev : (fun N => PowerSeries.coeff m
      (∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24)) =ᶠ[atTop]
      fun _ => PowerSeries.coeff m
        (∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) :=
    eventually_atTop.mpr ⟨N, fun N'' h => hconst N hN N'' h⟩
  exact (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm

open Polynomial in
private lemma truncPoly_toPowerSeries (N : ℕ) :
    ((truncPoly N : ℂ[X]) : PowerSeries ℂ) =
      ∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24 := by
  rw [truncPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]

open Polynomial in

private lemma iterate_deriv_polynomial_eval (p : ℂ[X]) (m : ℕ) :
    deriv^[m] (fun q : ℂ => p.eval q) = fun q => (derivative^[m] p).eval q := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, Function.iterate_succ',
      Function.comp_apply]
    funext q
    exact Polynomial.deriv _

open Polynomial in
private lemma truncPoly_eval (N : ℕ) (q : ℂ) :
    (truncPoly N).eval q = ∏ n ∈ Finset.range N, (1 - q ^ (n + 1)) ^ 24 := by
  simp [truncPoly, Polynomial.eval_prod]

private lemma tendstoLocallyUniformlyOn_trunc :
    TendstoLocallyUniformlyOn (fun N q => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1)) ^ 24) gfun atTop
      (Metric.ball (0 : ℂ) 1) := by
  have h1 : TendstoLocallyUniformlyOn (fun N q => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1)))
      (fun q => ∏' n : ℕ, (1 - q ^ (n + 1))) atTop (Metric.ball (0 : ℂ) 1) := by
    have := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      |>.tendstoLocallyUniformlyOn_finsetRange
    refine this.congr (fun N => ?_)
    intro q _
    simp
  have hc : ContinuousOn (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn

  have hpow : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun N q => (∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) ^ k)
      (fun q => (∏' n : ℕ, (1 - q ^ (n + 1))) ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      intro u hu x _
      exact ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun n y _ => refl_mem_uniformity hu⟩
    | succ k ih =>
      simp only [pow_succ]
      exact ih.mul₀ h1 (hc.pow k) hc
  refine ((hpow 24).congr fun N q _ => ?_).congr_right fun q hq => ?_
  · exact (Finset.prod_pow _ _ _).symm
  · exact ((ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow 24).symm

private lemma differentiableOn_gfun : DifferentiableOn ℂ gfun (Metric.ball (0 : ℂ) 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow 24

open Polynomial in

private lemma tendstoLocallyUniformlyOn_iterate_deriv_trunc (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N q => (derivative^[m] (truncPoly N)).eval q) (deriv^[m] gfun)
      atTop (Metric.ball (0 : ℂ) 1) := by
  induction m with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, truncPoly_eval] using tendstoLocallyUniformlyOn_trunc
  | succ m ih =>
    have h := ih.deriv (Eventually.of_forall fun N => (Polynomial.differentiable _).differentiableOn)
      Metric.isOpen_ball
    rw [Function.iterate_succ', Function.iterate_succ']
    refine h.congr fun N q _ => ?_
    simp only [Function.comp_apply, Polynomial.deriv]

open Polynomial in

private lemma iteratedDeriv_gfun_zero (m : ℕ) :
    iteratedDeriv m gfun 0 = m.factorial * PowerSeries.coeff m etaPow := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hlim : Tendsto (fun N => (derivative^[m] (truncPoly N)).eval 0) atTop
      (𝓝 (deriv^[m] gfun 0)) :=
    (tendstoLocallyUniformlyOn_iterate_deriv_trunc m).tendsto_at h0

  have hev : (fun N => (derivative^[m] (truncPoly N)).eval 0) =ᶠ[atTop]
      fun _ => (m.factorial : ℂ) * PowerSeries.coeff m etaPow := by
    refine eventually_atTop.mpr ⟨m + 1, fun N hN => ?_⟩
    simp only
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, ← Polynomial.coeff_coe, truncPoly_toPowerSeries,
      coeff_trunc_eq_coeff_etaPow m (by omega)]
  rw [iteratedDeriv_eq_iterate]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

private lemma hasSum_coeff_etaPow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => PowerSeries.coeff m etaPow * q ^ m) (gfun q) := by
  have hq' : q ∈ Metric.ball (0 : ℂ) 1 := by simpa using hq
  have h := Complex.hasSum_taylorSeries_on_ball differentiableOn_gfun hq'
  refine h.congr_fun fun m => ?_
  rw [iteratedDeriv_gfun_zero, sub_zero, smul_eq_mul, smul_eq_mul]
  field_simp
  rw [mul_div_assoc, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]

private lemma hasSum_coeff_X_mul_etaPow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => PowerSeries.coeff m (PowerSeries.X * etaPow) * q ^ m) (q * gfun q) := by
  have h := (hasSum_coeff_etaPow hq).mul_left q
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, PowerSeries.coeff_zero_X_mul,
    sub_zero]
  refine h.congr_fun fun m => ?_
  rw [PowerSeries.coeff_succ_X_mul, pow_succ]
  ring

private lemma discriminant_eq_qParam_mul_gfun (τ : ℍ) :
    ModularForm.discriminant τ = 𝕢 1 (τ : ℂ) * gfun (𝕢 1 (τ : ℂ)) := by

  rw [ModularForm.discriminant_eq_q_prod, gfun]

end ModularCurve

open ModularCurve in
theorem solution : UpperHalfPlane.qExpansion 1 ModularForm.discriminant = PowerSeries.X * ∏' n : ℕ, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24 := by
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ =>
      PowerSeries.coeff m (PowerSeries.X * etaPow) • 𝕢 1 (τ : ℂ) ^ m) (CuspForm.discriminant τ) := by
    intro τ
    simp_rw [smul_eq_mul, CuspForm.coe_discriminant, discriminant_eq_qParam_mul_gfun τ]
    exact hasSum_coeff_X_mul_etaPow (by exact_mod_cast UpperHalfPlane.norm_qParam_lt_one 1 τ)
  ext m
  have h := ModularFormClass.qExpansion_coeff_unique one_pos
    one_mem_strictPeriods_SL (f := CuspForm.discriminant) hsum m
  rw [CuspForm.coe_discriminant] at h
  rw [← h]
  rfl
end

end S_ModularCurve_qExpansion_discriminant_eq_X_mul_tprod
end P2MW
export P2MW.S_ModularCurve_qExpansion_discriminant_eq_X_mul_tprod (solution)
