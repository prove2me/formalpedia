-- Prove2me | solution 1 for Helfgott.thm_7_1_4_one_book
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:28:08.560881+00:00
-- url     : https://prove2.me/submissions/3ae2c7c2-b1d6-49a3-b2de-3dc6d32c1682

import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
import Definitions.hex_56.hex_72.Def_Helfgott_GRHPlatt
import Definitions.hex_1f.hex_34.Def_Helfgott_ScharReal
import Definitions.hex_5f.hex_0f.Def_Helfgott_Prop942BookV4
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification

set_option autoImplicit false

open Real MeasureTheory Set FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Thm714OneProof

open TernaryGoldbach (Schar)
open TernaryGoldbach.Helfgott (etaPlus hBase)
open TernaryGoldbach.MajorArcs (gC gL GRHUpTo prop_9_4_2 err942N errPZ)
open TernaryGoldbach.Explicit (Cg aH Z3g ZLg E1g E2g c3g BPz2 EB EA rhoB rhoA VgL thP thetaD Jl)

private theorem hBase_nonneg (t : ℝ) : 0 ≤ hBase t := by
  unfold hBase
  split_ifs with h
  · have : 0 ≤ 2 - t := by linarith [h.2]
    have : 0 ≤ t := h.1
    positivity
  · exact le_rfl

private theorem Cg_eq_integral : Cg = ∫ t in (0:ℝ)..2, t * (2 - t) ^ 3 * Real.exp (t - 1 / 2) := by
  have e1 : ∀ u, ‖gC u‖ = Real.exp u • (hBase (Real.exp u) / Real.exp u) := by
    intro u
    rw [gC, Complex.norm_real, Real.norm_eq_abs, gL, abs_of_nonneg (hBase_nonneg _), smul_eq_mul]
    field_simp
  rw [Cg]
  simp_rw [e1]
  rw [integral_comp_exp_book (fun y => hBase y / y)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => TernaryGoldbach.MajorArcs.hBase_div_eq ht),
    setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num)]
  have hs : Ioi (0:ℝ) ∩ Icc 0 2 = Ioc 0 2 := by
    ext t
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, le_of_lt h1, h3⟩
  rw [hs]

private theorem Cg_eq : Cg = 92 * Real.exp (-(1 / 2)) - 12 * Real.exp (3 / 2) := by
  rw [Cg_eq_integral]
  set F : ℝ → ℝ := fun t => (-t ^ 4 + 10 * t ^ 3 - 42 * t ^ 2 + 92 * t - 92) * Real.exp (t - 1 / 2)
  have hF : ∀ t, HasDerivAt F (t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 4 + 10 * x ^ 3 - 42 * x ^ 2 + 92 * x - 92)
        (-(4 * t ^ 3) + 10 * (3 * t ^ 2) - 42 * (2 * t) + 92) t := by
      have d := (((((hasDerivAt_id' t).pow 4).neg.add (((hasDerivAt_id' t).pow 3).const_mul (10:ℝ))).sub
        (((hasDerivAt_id' t).pow 2).const_mul (42:ℝ))).add ((hasDerivAt_id' t).const_mul (92:ℝ))).sub_const (92:ℝ)
      exact d.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x - 1 / 2)) (Real.exp (t - 1 / 2)) t := by
      simpa using ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t : ℝ => t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)).intervalIntegrable _ _)]
  simp only [F]
  norm_num
  ring

private theorem Cg_le : Cg ≤ 2.03 := by
  rw [Cg_eq]
  have hs : (1.648721 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 2 by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have he := Real.exp_one_gt_d9
  have h32 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hm : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
  rw [h32, hm]
  have hinv : (Real.exp (1 / 2))⁻¹ ≤ 1 / 1.648721 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs
  nlinarith [Real.exp_pos (1 / 2)]

private theorem two_aH_le : 2 * aH ≤ 63.662 := by
  have h := TernaryGoldbach.Explicit.two_pi_aH
  have hpi := Real.pi_gt_d6
  have ha := TernaryGoldbach.Explicit.aH_pos
  nlinarith

private theorem cA_le : Cg * (2 * aH) ≤ 129.24 := by
  have := Cg_le; have := two_aH_le
  have := TernaryGoldbach.Explicit.Cg_nonneg; have := TernaryGoldbach.Explicit.aH_pos
  nlinarith

private theorem cA_nonneg : 0 ≤ Cg * (2 * aH) := by
  have := TernaryGoldbach.Explicit.Cg_nonneg; have := TernaryGoldbach.Explicit.aH_pos; positivity

private theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

private theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

private theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun _ _ => by positivity)
    (Real.exp_pos _).le

private theorem mul_exp_anti {c t₀ t : ℝ} (_hc : 0 < c) (ht₀ : 1 ≤ c * t₀) (ht : t₀ ≤ t) :
    t * Real.exp (-(c * t)) ≤ t₀ * Real.exp (-(c * t₀)) := by
  have ht₀0 : 0 < t₀ := by
    by_contra h; push Not at h; nlinarith
  have h1 : Real.exp (-(c * t)) = Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 + c * (t - t₀) ≤ Real.exp (c * (t - t₀)) := by
    have := Real.add_one_le_exp (c * (t - t₀)); linarith
  have h3 : t ≤ t₀ * (1 + c * (t - t₀)) := by nlinarith
  rw [h1]
  have hE : 0 < Real.exp (-(c * t₀)) := Real.exp_pos _
  have h4 : t * Real.exp (-(c * (t - t₀))) ≤ t₀ := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t ≤ t₀ * (1 + c * (t - t₀)) := h3
      _ ≤ t₀ * Real.exp (c * (t - t₀)) := mul_le_mul_of_nonneg_left h2 ht₀0.le
  calc t * (Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))))
      = Real.exp (-(c * t₀)) * (t * Real.exp (-(c * (t - t₀)))) := by ring
    _ ≤ Real.exp (-(c * t₀)) * t₀ := mul_le_mul_of_nonneg_left h4 hE.le
    _ = t₀ * Real.exp (-(c * t₀)) := by ring

private theorem log_le_of_le_exp {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h

private theorem neg_log0355_le : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

private theorem log_ratio_23_ge : 1.4696 ≤ Real.log (10 / 2.3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.7348) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.4696 = Real.exp 0.7348 * Real.exp 0.7348 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 0.7348]

private theorem log_ratio_3_ge : 1.2039 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.60195) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.2039 = Real.exp 0.60195 * Real.exp 0.60195 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 0.60195]

private theorem rhoB_le : rhoB ≤ 0.5406 := by
  unfold rhoB
  have h := exp_split_ge 0 (u := 0.61512) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

private theorem exp_neg74_le : Real.exp (-74) ≤ 1e-32 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := exp_nat_ge 74
  norm_num at this ⊢; linarith

private theorem log9201_le : Real.log 9201 ≤ 9.2 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 9 (u := 0.2) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

private theorem log_1e8p_le : Real.log (1e8 + 25.48) ≤ 18.43 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.43) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

private theorem log_125e8p_le : Real.log (1.25 * (1e8 + 14.48)) ≤ 18.65 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.65) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

private theorem log_BPz2_le : Real.log (BPz2 (1e8 + 3.48) / 0.355) ≤ 200 := by
  have hT : BPz2 (1e8 + 3.48) ≤ 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by
    unfold BPz2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1e8 + 3.48)]
    norm_num
  have hpos : (0:ℝ) < 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by positivity
  have hB0 : 0 < BPz2 (1e8 + 3.48) := by unfold BPz2; positivity
  refine (Real.log_le_log (div_pos hB0 (by norm_num)) (div_le_div_of_nonneg_right hT (by norm_num))).trans ?_
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have := log9201_le; have := log_1e8p_le; have := log_125e8p_le; have := neg_log0355_le
  push_cast; linarith

private theorem log_BPz2_zero_le : Real.log (BPz2 0 / 0.355) ≤ 40 := by
  have hv : BPz2 0 = 9200 * 22 * (1.25 * 11) ^ 9 + 20 * 22 ^ 3 * (1.25 * 11) ^ 2 := by
    unfold BPz2; norm_num
  rw [hv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_nat_ge 40
  norm_num at h ⊢; linarith

private theorem ZLz_le : ZLg BPz2 1e8 ≤ 136.1 := by
  unfold ZLg
  have h := log_BPz2_le; have hl := log_ratio_23_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos (1e8 + 3.48)]

private theorem Z3z_le : Z3g BPz2 1e8 ≤ 166.2 := by
  unfold Z3g
  have hm : Real.log (BPz2 1e8 / 0.355) ≤ Real.log (BPz2 (1e8 + 3.48) / 0.355) :=
    TernaryGoldbach.Explicit.polyDatum_zeta2.log_mono
      (by rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num)
  have h := hm.trans log_BPz2_le; have hl := log_ratio_3_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos 1e8]

private theorem cE0_le : Cg * 300 * (2 * aH) ≤ 38772 := by
  have := cA_le
  have e : Cg * 300 * (2 * aH) = 300 * (Cg * (2 * aH)) := by ring
  rw [e]; linarith

private theorem cKv_le : Cg * (300 * Real.exp 1) * (2 * aH) ≤ 1.054e5 := by
  have h1 := cA_le; have h0 := cA_nonneg; have he := Real.exp_one_lt_d9
  have e : Cg * (300 * Real.exp 1) * (2 * aH) = 300 * Real.exp 1 * (Cg * (2 * aH)) := by ring
  rw [e]
  have : 300 * Real.exp 1 * (Cg * (2 * aH)) ≤ 300 * 2.7182818286 * 129.24 :=
    mul_le_mul (by linarith) h1 h0 (by norm_num)
  linarith

private theorem cKv_nonneg : 0 ≤ Cg * (300 * Real.exp 1) * (2 * aH) := by
  have := TernaryGoldbach.Explicit.Cg_nonneg; have := TernaryGoldbach.Explicit.aH_pos; positivity

private theorem thP_bounds {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    2 / thP δ ≤ 4.2858e6 ∧ 2 / thP δ ^ 2 ≤ 9.1838e12 := by
  have hθ : 0.28 / 600001 ≤ thP δ := by
    unfold thP
    refine le_min ?_ (by norm_num)
    unfold thetaD
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hθ0 : (0:ℝ) < 0.28 / 600001 := by norm_num
  constructor
  · calc 2 / thP δ ≤ 2 / (0.28 / 600001) := div_le_div_of_nonneg_left (by norm_num) hθ0 hθ
      _ ≤ 4.2858e6 := by norm_num
  · calc 2 / thP δ ^ 2 ≤ 2 / (0.28 / 600001) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hθ0.le hθ 2)
      _ ≤ 9.1838e12 := by norm_num

private theorem log2_const_le : 2 / Real.log 2 + 4.8 ≤ 7.6855 := by
  have := Real.log_two_gt_d9
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; nlinarith

private theorem log2_const_nonneg : 0 ≤ 2 / Real.log 2 + 4.8 := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity

private theorem VgL_le {D : ℝ} (_hD0 : 0 ≤ D) (hD : D ≤ 133.48) {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    VgL D (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) ≤ 2e19 := by
  obtain ⟨h1, h2⟩ := thP_bounds hδ
  have _hθ0 := TernaryGoldbach.Explicit.thP_pos δ
  unfold VgL
  have hX : (D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2) ≤ (133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12 := by
    gcongr
  have hX0 : 0 ≤ (D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2) := by positivity
  have hK := cKv_le; have hK0 := cKv_nonneg
  have hl := log2_const_le; have hl0 := log2_const_nonneg
  calc Cg * (300 * Real.exp 1) * (2 * aH) * (2 / Real.log 2 + 4.8) *
        ((D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2))
      ≤ 1.054e5 * 7.6855 * ((133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12) := by gcongr
    _ ≤ 2e19 := by norm_num

private theorem E2_gen_le {B : ℝ → ℝ} {κ T0 δ T1 u0 Z C IA EBb EAb : ℝ}
    (hT1 : 7 ≤ T1) (hT1' : T1 ≤ T0 - 200)
    (hEBb : 0.892 * (T1 * Real.exp (-(0.1598 * T1))) ≤ EBb)
    (hu0 : 10 ≤ u0) (hu : δ ≠ 0 → u0 ≤ (T0 - 200) / (π * |δ|))
    (hEAb : 0.588 * (u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2)) ≤ EAb)
    (hZ0 : 0 ≤ Z3g B T0) (hZ : Z3g B T0 ≤ Z) (hC0 : 0 ≤ c3g κ T0) (hC : c3g κ T0 ≤ C)
    (hIA : 1 / (1 - rhoA δ) ≤ IA) :
    E2g B κ T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) ≤
      129.24 * (EBb * (2 * Z * 2.1768 + 2 * C * 2.1768 ^ 2) + EAb * (2 * Z * IA + 2 * C * IA ^ 2)) := by
  have hEB : EB (T0 - 200) ≤ EBb := by
    unfold EB
    have hm := mul_exp_anti (c := 0.1598) (t₀ := T1) (t := T0 - 200) (by norm_num) (by linarith) hT1'
    rw [show -0.1598 * (T0 - 200) = -(0.1598 * (T0 - 200)) by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hEBb
  have hEB0 := TernaryGoldbach.Explicit.EB_nonneg (by linarith : (0:ℝ) ≤ T0 - 200)
  have hEBb0 : 0 ≤ EBb := hEB0.trans hEB
  have hEAb0 : 0 ≤ EAb := le_trans (by positivity) hEAb
  have hEA : EA (T0 - 200) δ ≤ EAb := by
    unfold EA
    split_ifs with hδ0
    · exact hEAb0
    · have hg := TernaryGoldbach.Explicit.gauss_sq_anti hu0 (hu hδ0)
      calc 0.588 * ((T0 - 200) / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * ((T0 - 200) / (π * |δ|)) ^ 2)
          = 0.588 * (((T0 - 200) / (π * |δ|)) ^ 2 *
              Real.exp (-0.1065 * ((T0 - 200) / (π * |δ|)) ^ 2)) := by ring
        _ ≤ 0.588 * (u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2)) := by gcongr
        _ ≤ EAb := hEAb
  have hEA0 := TernaryGoldbach.Explicit.EA_nonneg (T0 - 200) δ
  have hB := rhoB_le
  have hB1 : 1 / (1 - rhoB) ≤ 2.1768 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hB0 : 0 ≤ 1 / (1 - rhoB) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have hA0 : 0 ≤ 1 / (1 - rhoA δ) := by
    have := TernaryGoldbach.Explicit.rhoA_lt_one δ; rw [one_div]; exact inv_nonneg.2 (by linarith)
  have hIA0 : 0 ≤ IA := hA0.trans hIA
  have hZp : 0 ≤ Z := hZ0.trans hZ
  have hCp : 0 ≤ C := hC0.trans hC
  unfold E2g
  rw [div_eq_mul_one_div (2 * Z3g B T0) (1 - rhoB), div_eq_mul_one_div (2 * c3g κ T0) ((1 - rhoB) ^ 2),
    div_eq_mul_one_div (2 * Z3g B T0) (1 - rhoA δ),
    div_eq_mul_one_div (2 * c3g κ T0) ((1 - rhoA δ) ^ 2), ← one_div_pow, ← one_div_pow]
  have hX : 2 * Z3g B T0 * (1 / (1 - rhoB)) + 2 * c3g κ T0 * (1 / (1 - rhoB)) ^ 2 ≤
      2 * Z * 2.1768 + 2 * C * 2.1768 ^ 2 := by
    have h1 : Z3g B T0 * (1 / (1 - rhoB)) ≤ Z * 2.1768 := mul_le_mul hZ hB1 hB0 hZp
    have h2 : c3g κ T0 * (1 / (1 - rhoB)) ^ 2 ≤ C * 2.1768 ^ 2 :=
      mul_le_mul hC (pow_le_pow_left₀ hB0 hB1 2) (by positivity) hCp
    linarith
  have hY : 2 * Z3g B T0 * (1 / (1 - rhoA δ)) + 2 * c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 ≤
      2 * Z * IA + 2 * C * IA ^ 2 := by
    have h1 : Z3g B T0 * (1 / (1 - rhoA δ)) ≤ Z * IA := mul_le_mul hZ hIA hA0 hZp
    have h2 : c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 ≤ C * IA ^ 2 :=
      mul_le_mul hC (pow_le_pow_left₀ hA0 hIA 2) (by positivity) hCp
    linarith
  have hX0 : 0 ≤ 2 * Z3g B T0 * (1 / (1 - rhoB)) + 2 * c3g κ T0 * (1 / (1 - rhoB)) ^ 2 := by positivity
  have hY0 : 0 ≤ 2 * Z3g B T0 * (1 / (1 - rhoA δ)) + 2 * c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 := by positivity
  have hcA := cA_le
  have hEB' : Cg * (2 * aH) * EB (T0 - 200) ≤ 129.24 * EBb := mul_le_mul hcA hEB hEB0 (by norm_num)
  have hEA' : Cg * (2 * aH) * EA (T0 - 200) δ ≤ 129.24 * EAb := mul_le_mul hcA hEA hEA0 (by norm_num)
  have h1 := mul_le_mul hEB' hX hX0 (by positivity)
  have h2 := mul_le_mul hEA' hY hY0 (by positivity)
  linarith

private theorem EBb_small {T1 : ℝ} (h : 74 ≤ 0.1598 * T1) {c : ℝ} (hc : 0.892 * (T1 * 1e-32) ≤ c) :
    0.892 * (T1 * Real.exp (-(0.1598 * T1))) ≤ c := by
  have _hT : 0 ≤ T1 := by linarith
  have he : Real.exp (-(0.1598 * T1)) ≤ 1e-32 :=
    (Real.exp_le_exp.2 (by linarith : -(0.1598 * T1) ≤ -74)).trans exp_neg74_le
  exact le_trans (by gcongr) hc

private theorem EAb_265 : 0.588 * ((26.5:ℝ) ^ 2 * Real.exp (-0.1065 * (26.5:ℝ) ^ 2)) ≤ 4.13e-30 := by
  have he : Real.exp (-0.1065 * (26.5:ℝ) ^ 2) ≤ 1e-32 :=
    (Real.exp_le_exp.2 (by norm_num)).trans exp_neg74_le
  calc 0.588 * ((26.5:ℝ) ^ 2 * Real.exp (-0.1065 * (26.5:ℝ) ^ 2)) ≤ 0.588 * ((26.5:ℝ) ^ 2 * 1e-32) := by gcongr
    _ ≤ 4.13e-30 := by norm_num

private theorem IA_le {δ D IA : ℝ} (hδ : |δ| ≤ D) (h : 1 + 3.1416 * (D + 1) / (1.93 * 4.4) ≤ IA) :
    1 / (1 - rhoA δ) ≤ IA := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hda : 0 < |δ| + 1 := by linarith [abs_nonneg δ]
  unfold rhoA
  refine (TernaryGoldbach.Explicit.inv_one_sub_exp_neg_le (div_pos (by norm_num) (mul_pos hpi0 hda))).trans ?_
  rw [one_div_div]
  have : π * (|δ| + 1) / (1.93 * 4.4) ≤ 3.1416 * (D + 1) / (1.93 * 4.4) :=
    div_le_div_of_nonneg_right (mul_le_mul hpi.le (by linarith) (by positivity)
      (by linarith [abs_nonneg δ])) (by norm_num)
  linarith

private theorem c3g_le {κ T0 Tm C : ℝ} (_hκ : 0 ≤ κ) (hTm : 0 < Tm) (hT : Tm ≤ T0)
    (h : κ * 4.4 ≤ C * (Tm * 1.2039)) : c3g κ T0 ≤ C := by
  unfold c3g
  have hl := log_ratio_3_ge
  have hT0 : 0 < T0 := lt_of_lt_of_le hTm hT
  rw [div_div, div_le_iff₀ (mul_pos hT0 (by linarith))]
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have : C * (Tm * 1.2039) < 0 := mul_neg_of_neg_of_pos hC (by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hT hC, mul_le_mul_of_nonneg_left hl (mul_nonneg hC hT0.le)]

private theorem c3g_nonneg {κ T0 : ℝ} (_hκ : 0 ≤ κ) (_hT0 : 0 < T0) : 0 ≤ c3g κ T0 :=
  div_nonneg (by positivity) (TernaryGoldbach.Explicit.log_ratio_pos (by norm_num) (by norm_num)).le

private theorem u_le {δ D u0 T0 q : ℝ} (_hq : 0 < q) (hδ : |δ| ≤ D / q) (hu0 : 0 ≤ u0)
    (h : u0 * (3.1416 * (D / q)) ≤ T0 - 200) : δ ≠ 0 → u0 ≤ (T0 - 200) / (π * |δ|) := by
  intro hδ0
  have hpi := Real.pi_lt_d4
  have _hd : 0 < |δ| := abs_pos.2 hδ0
  rw [le_div_iff₀ (by positivity)]
  have h1 : π * |δ| ≤ 3.1416 * (D / q) := mul_le_mul hpi.le hδ (abs_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h1 hu0).trans h

private theorem sqrt_x_ge' {x : ℝ} (hx : 4.9e26 ≤ x) : 2.2135e13 ≤ √x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

private theorem errPZ_le {x : ℝ} (hx : 4.9e26 ≤ x) {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    errPZ 1e8 δ x ≤ 1e-18 + 6.24e6 / √x := by
  have hx0 : 0 < x := by linarith
  have hsx := sqrt_x_ge' hx
  have hE1 : E1g BPz2 1e8 (2 * π * 0.6403) (2 * π * 1.129) ≤ 6.24e6 := by
    set A := (Jl 1e8 : ℝ) * 3.48 with hA
    have hA1 : A ≤ 1e8 + 3.48 := by
      rw [hA]; unfold Jl; push_cast
      have := Nat.floor_le (show (0:ℝ) ≤ 1e8 / 3.48 by positivity)
      rw [le_div_iff₀ (by norm_num)] at this
      linarith
    have _hA0 : 0 ≤ A := by positivity
    have _hpi := Real.pi_lt_d4
    have h1 : √(2 * π * 0.6403 * (2 * A)) ≤ 28367 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_pos]
    have h2 : √(2 * π * 1.129 * (2 * A)) ≤ 37667 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_pos]
    have hZ := ZLz_le
    have hZ0 : 0 ≤ ZLg BPz2 1e8 :=
      div_nonneg (TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos _).le
        (TernaryGoldbach.Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
    unfold E1g
    rw [← hA]
    have hX : (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) ≤ 45818.5 := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1 / 3.48)
      norm_num at this ⊢; linarith
    have hX0 : 0 ≤ (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) := by
      positivity
    calc ZLg BPz2 1e8 * ((1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)))
        ≤ 136.1 * 45818.5 := mul_le_mul hZ hX hX0 (by norm_num)
      _ ≤ 6.24e6 := by norm_num
  have hD : |δ| ≤ 6e5 / (1:ℝ) := by simpa using hδ
  have hZ0 : 0 ≤ Z3g BPz2 1e8 :=
    div_nonneg (TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos _).le
      (TernaryGoldbach.Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
  have _hE2 : E2g BPz2 10 1e8 (Cg * (2 * aH) * EB (1e8 - 200)) (Cg * (2 * aH) * EA (1e8 - 200) δ) rhoB
      (rhoA δ) ≤ 1e-19 := by
    refine (E2_gen_le (T1 := 1000) (u0 := 26.5) (Z := 166.2) (C := 3.66e-7) (IA := 2.22e5) (EBb := 9e-30)
      (EAb := 4.13e-30) (by norm_num) (by norm_num) (EBb_small (by norm_num) (by norm_num)) (by norm_num)
      (u_le one_pos hD (by norm_num) (by norm_num)) EAb_265 hZ0 Z3z_le
      (c3g_nonneg (by norm_num) (by norm_num)) (c3g_le (by norm_num) (by norm_num) le_rfl (by norm_num))
      (IA_le hδ (by norm_num))).trans (by norm_num)
  have hZ : Z3g BPz2 0 ≤ 33.23 := by
    unfold Z3g
    have h := log_BPz2_zero_le; have hl := log_ratio_3_ge
    rw [div_le_iff₀ (by linarith)]
    nlinarith [TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos 0]
  have hZ00 : 0 ≤ Z3g BPz2 0 :=
    div_nonneg (TernaryGoldbach.Explicit.polyDatum_zeta2.log_pos _).le
      (TernaryGoldbach.Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
  have _ha : Cg * 300 * (2 * aH) * Z3g BPz2 0 / x ≤ 1e-20 := by
    have hc := cE0_le
    have h1 : Cg * 300 * (2 * aH) * Z3g BPz2 0 ≤ 38772 * 33.23 := mul_le_mul hc hZ hZ00 (by norm_num)
    rw [div_le_iff₀ hx0]
    nlinarith
  have _hV := VgL_le (D := 3) (by norm_num) (by norm_num) hδ
  have _hd : VgL 3 (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π * (x * √x)) ≤ 1e-20 := by
    have hpi := Real.pi_gt_three
    have hpi0 : 0 < π := Real.pi_pos
    have hxx : 1e26 * 2e13 ≤ x * √x := mul_le_mul (by linarith) (by linarith) (by norm_num) hx0.le
    have hdenom : 0 < 2 * π * (x * √x) := by nlinarith
    rw [div_le_iff₀ hdenom]
    have : 1e-20 * (2 * 3 * (1e26 * 2e13)) ≤ 1e-20 * (2 * π * (x * √x)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    have : (2e19 : ℝ) ≤ 1e-20 * (2 * 3 * (1e26 * 2e13)) := by norm_num
    linarith
  have _hb : E1g BPz2 1e8 (2 * π * 0.6403) (2 * π * 1.129) / √x ≤ 6.24e6 / √x :=
    div_le_div_of_nonneg_right hE1 (Real.sqrt_nonneg _)
  unfold errPZ
  linarith

private theorem hT0_of {q δ D T0 : ℝ} (_hq : 0 < q) (hδ : |δ| ≤ D / q) (h1 : 10 * 3.1416 * D / q ≤ T0 - 200)
    (h2 : 250 ≤ T0) : 200 + max (10 * π * |δ|) 50 ≤ T0 := by
  have hpi := Real.pi_lt_d4
  have : 10 * π * |δ| ≤ 10 * 3.1416 * (D / q) :=
    mul_le_mul (by linarith) hδ (abs_nonneg _) (by norm_num)
  have e : 10 * 3.1416 * (D / q) = 10 * 3.1416 * D / q := by ring
  have := max_le (show 10 * π * |δ| ≤ T0 - 200 by linarith) (show (50:ℝ) ≤ T0 - 200 by linarith)
  linarith

end Thm714OneProof

theorem solution {x : ℝ} (hx : 4.9e26 ≤ x) (χ : DirichletCharacter ℂ 1)
    {δ : ℝ} (hδ : |δ| ≤ 600000) :
    ‖Helfgott.ScharR χ (fun n => ((ArithmeticFunction.vonMangoldt n *
        TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) -
      𝓕 (fun u => (TernaryGoldbach.Helfgott.etaPlus u : ℂ)) (-δ) * x‖ ≤
      (1e-18 + 6.24e6 / √x) * x := by
  have hχ : χ.IsPrimitive := by
    rw [Subsingleton.elim χ 1]; exact DirichletCharacter.isPrimitive_one_level_one
  have hT0 : 200 + max (10 * Real.pi * |δ|) 50 ≤ (1e8 : ℝ) :=
    Thm714OneProof.hT0_of (q := 1) one_pos (by simpa using hδ) (by norm_num) (by norm_num)
  have hG : TernaryGoldbach.MajorArcs.GRHUpTo χ 1e8 := by
    intro ρ h0 h1 h2 h3
    have hp := (WeakGoldbach.platt_grh_verification 1 χ hχ).1 odd_one (by norm_num) ρ h0 h1 h2
    exact hp (by simpa using h3)
  have h := TernaryGoldbach.MajorArcs.prop_9_4_2 (x := x) (by linarith) δ χ hχ hT0 hG
  simp only [ite_true] at h
  have hS : Helfgott.ScharR χ (fun n => ((ArithmeticFunction.vonMangoldt n *
      TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) =
      TernaryGoldbach.Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n *
      TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) := rfl
  rw [hS]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  unfold TernaryGoldbach.MajorArcs.err942N
  simp only [ite_true]
  exact Thm714OneProof.errPZ_le hx (by linarith)
