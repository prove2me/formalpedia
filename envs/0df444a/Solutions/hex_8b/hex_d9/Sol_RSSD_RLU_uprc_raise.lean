-- Prove2me | solution 1 for RSSD.RLU.uprc_raise
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:18.874627+00:00
-- url     : https://prove2.me/submissions/a7edb5a1-bc6e-4cc3-9e37-dc04157db1c7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD













section

open MeasureTheory
open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering
namespace RLU



















lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity




lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring




lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)







lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]







lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [RLU.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [RLU.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring





lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt


lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring









lemma R1t_diff (A t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (R1t A) t := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) t :=
    (differentiableAt_const A).mul differentiableAt_id
  have hP := (diff_PJ1 (A * t)).comp t hlin
  have hQ := (diff_Q1 (A * t)).comp t hlin
  have hl := (hasDerivAt_ell t ht.ne').differentiableAt
  have hJd := (hasDerivAt_Jt A t).differentiableAt
  have hl1 : DifferentiableAt ℝ ell1 t := (differentiableAt_const _).mul (differentiableAt_inv ht.ne')
  exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hl1)).add
    ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ))

lemma J1t_diff (A t : ℝ) : DifferentiableAt ℝ (J1t A) t :=
  (differentiableAt_const A).mul ((diff_PJ1 (A * t)).comp t
    ((differentiableAt_const A).mul differentiableAt_id))







lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h


/-- the kernel of the radiation condition, explicitly -/
lemma dPhi_dy2_eq (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : x 1 < h) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, x 1 < s → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ‖Qp1 k ρ‖ ≤ C * ρ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  refine ⟨C0 / 2, fun ρ hρ => ?_⟩
  set r := Real.sqrt ρ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hρ
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = ρ := Real.sq_sqrt (by linarith)
  set y : R2 := EuclideanSpace.single 0 r
  have hy : ‖y - 0‖ = r := by
    rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
  have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
  obtain ⟨-, hgrad⟩ := hC0 0 y (by rw [hy]; exact hr1)
  rw [hy] at hgrad
  -- the derivative in the radial direction
  have hloc : (fun y' => Phi k y' 0) =ᶠ[𝓝 y] fun y' => Qp k (‖y' - 0‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
    exact phi_eq_Qp k hk w 0 hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - 0‖ ^ 2) (2 • innerSL ℝ (y - 0)) y :=
    (((hasFDerivAt_id y).sub_const 0).norm_sq).congr_fderiv (by ext v; simp)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖y - 0‖ ^ 2)) ((fun y' : R2 => ‖y' - 0‖ ^ 2) y) :=
    hasDerivAt_Qp k _ (by rw [hy]; positivity)
  have hF := hPx.hasFDerivAt.comp y hN
  have hF' : HasFDerivAt (fun y' => Qp k (‖y' - 0‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖y - 0‖ ^ 2))).comp
        (2 • innerSL ℝ (y - 0))) y := hF
  set u : R2 := r⁻¹ • (y - 0)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]; field_simp
  have hval : fderiv ℝ (fun y' => Phi k y' 0) y u = ((2 * r : ℝ) : ℂ) * Qp1 k ρ := by
    rw [hloc.fderiv_eq, hF'.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, u]
    rw [hy, hrr]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  have hle : ‖fderiv ℝ (fun y' => Phi k y' 0) y u‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hu, mul_one]; exact hgrad
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hr32 : r ^ (-(1 / 2 : ℝ)) / (2 * r) = ρ ^ (-(3 / 4 : ℝ)) / 2 := by
    rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    have hρ0 : 0 < ρ := by linarith
    rw [show (1 / 2 : ℝ) * -(1 / 2) = -(3 / 4) + 1 / 2 by norm_num, Real.rpow_add hρ0]
    have : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    field_simp
  have : ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := this
    _ = C0 * (r ^ (-(1 / 2 : ℝ)) / (2 * r)) := by ring
    _ = C0 / 2 * ρ ^ (-(3 / 4 : ℝ)) := by rw [hr32]; ring



lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx



lemma phi0_contDiffOn3 (z : R2) :
    ContDiffOn ℝ 3 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 3 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 3 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 3 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 3
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 3
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn3 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 3 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 3 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 3 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 3 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn3 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

/-- derivative of a CLM-valued function evaluated at a fixed vector -/
lemma fderiv_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x a : R2) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => F y v) x a = fderiv ℝ F x a v := by
  have h := ((ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have e : (fun y => F y v) = (ContinuousLinearMap.apply ℝ G v) ∘ F := by
    funext y; rfl
  rw [e, h]
  rfl

lemma diff_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x : R2) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => F y v) x :=
  hF.clm_apply (differentiableAt_const v)

lemma hasFDerivAt_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (F' : R2 →L[ℝ] (R2 →L[ℝ] G)) (v x : R2) (hF : HasFDerivAt F F' x) :
    HasFDerivAt (fun y => F y v) ((ContinuousLinearMap.apply ℝ G v).comp F') x := by
  have := (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF
  exact this

lemma lap_formula (g : R2 → ℂ) (y : R2) :
    Laplacian.laplacian g y = ∑ i, fderiv ℝ (fderiv ℝ g) y (stdOrthonormalBasis ℝ R2 i)
      (stdOrthonormalBasis ℝ R2 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

lemma helmholtz_dir (f : R2 → ℂ) (U : Set R2) (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    (κ : ℂ) (hH : ∀ y ∈ U, Laplacian.laplacian f y + κ * f y = 0) (ν : R2) :
    ∀ x ∈ U, Laplacian.laplacian (fun y => fderiv ℝ f y ν) x + κ * fderiv ℝ f x ν = 0 := by
  intro x hx
  set D := fderiv ℝ f
  set D2 := fderiv ℝ D
  set D3 := fderiv ℝ D2
  set b := stdOrthonormalBasis ℝ R2
  have hc : ∀ y ∈ U, ContDiffAt ℝ 3 f y := fun y hy => (hf y hy).contDiffAt (hU.mem_nhds hy)
  have hD2c : ∀ y ∈ U, ContDiffAt ℝ 2 D y := fun y hy => (hc y hy).fderiv_right (by norm_num)
  have hDd : ∀ y ∈ U, DifferentiableAt ℝ D y := fun y hy =>
    (hD2c y hy).differentiableAt (by norm_num)
  have hD2d : ∀ y ∈ U, DifferentiableAt ℝ D2 y := fun y hy =>
    ((hD2c y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  -- symmetry of `D3`
  have sym1 : ∀ a c e : R2, D3 x a c e = D3 x c a e := fun a c e => by
    have := ((hD2c x hx).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) a c
    exact congrArg (fun L => L e) this
  have sym2 : ∀ a c e : R2, D3 x a c e = D3 x a e c := fun a c e => by
    have hfun : (fun y => D2 y c e) =ᶠ[𝓝 x] fun y => D2 y e c := by
      filter_upwards [hev] with y hy
      exact ((hc y hy).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)) c e
    have h1 := fderiv_apply_vec (fun y => D2 y c) e x a
      (diff_apply_vec D2 c x (hD2d x hx))
    have h2 := fderiv_apply_vec (fun y => D2 y e) c x a
      (diff_apply_vec D2 e x (hD2d x hx))
    have h3 := fderiv_apply_vec D2 c x a (hD2d x hx)
    have h4 := fderiv_apply_vec D2 e x a (hD2d x hx)
    rw [hfun.fderiv_eq, h2, h4] at h1
    rw [h3] at h1
    exact h1.symm
  -- the Laplacian of the directional derivative
  set g : R2 → ℂ := fun y => D y ν
  have hgD : ∀ y ∈ U, ∀ c, fderiv ℝ g y c = D2 y c ν := fun y hy c =>
    fderiv_apply_vec D ν y c (hDd y hy)
  set H : R2 → (R2 →L[ℝ] ℂ) := fun y => (ContinuousLinearMap.apply ℝ ℂ ν).comp (D2 y)
  have hgH : fderiv ℝ g =ᶠ[𝓝 x] H := by
    filter_upwards [hev] with y hy
    ext c
    rw [hgD y hy c]
    rfl
  have hHd : DifferentiableAt ℝ H x :=
    (differentiableAt_const _).clm_comp (hD2d x hx)
  have hlap : Laplacian.laplacian g x = ∑ i, D3 x (b i) (b i) ν := by
    rw [lap_formula, hgH.fderiv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← fderiv_apply_vec H (b i) x (b i) hHd]
    have e : (fun y => H y (b i)) = fun y => D2 y (b i) ν := by funext y; rfl
    rw [e, fderiv_apply_vec (fun y => D2 y (b i)) ν x (b i)
      (diff_apply_vec D2 (b i) x (hD2d x hx)),
      fderiv_apply_vec D2 (b i) x (b i) (hD2d x hx)]
  -- the derivative of the Laplacian of `f`
  have hLf : ∀ y, Laplacian.laplacian f y = ∑ i, D2 y (b i) (b i) := fun y => lap_formula f y
  have hderL : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i))
      (∑ i, (ContinuousLinearMap.apply ℝ ℂ (b i)).comp
        ((ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℂ) (b i)).comp (D3 x))) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact hasFDerivAt_apply_vec (fun y => D2 y (b i)) _ (b i) x
      (hasFDerivAt_apply_vec D2 (D3 x) (b i) x (hD2d x hx).hasFDerivAt)
  have hderK : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i)) (-κ • D x) x := by
    have h0 : HasFDerivAt (fun y => -κ * f y) (-κ • D x) x :=
      ((hc x hx).differentiableAt (by norm_num)).hasFDerivAt.const_mul (-κ)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    rw [← hLf y]
    linear_combination hH y hy
  have hval := congrArg (fun L => L ν) (hderL.unique hderK)
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hval
  show Laplacian.laplacian g x + κ * D x ν = 0
  rw [hlap]
  have hs : ∑ i, D3 x (b i) (b i) ν = ∑ i, D3 x ν (b i) (b i) :=
    Finset.sum_congr rfl fun i _ => by rw [sym2, sym1, sym2]
  rw [hs, hval]
  ring

theorem dh (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    IsHelmholtzOn {x | x ≠ z} k (dipoleSource k z ν) := by
  intro x hx
  exact helmholtz_dir (fun x => Phi k x z) {x | x ≠ z} isOpen_ne (phi_contDiffOn3 k hk z)
    ((k : ℂ) ^ 2) (fun y hy => phi_helmholtz k hk z y hy) ν x hx



lemma hasDerivAt_Qp1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Qp2 k t) t := by
  have h1 := (R1t_diff (k ^ 2 / 4) t ht)
  have h2 := (J1t_diff (k ^ 2 / 4) t)
  have : DifferentiableAt ℝ (Qp1 k) t := by
    unfold Qp1
    exact (Complex.ofRealCLM.differentiableAt.comp t h1).add
      ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp t h2))
  exact this.hasDerivAt

lemma ode_Qp (k t : ℝ) (ht : 0 < t) : Qp1 k t + t * Qp2 k t = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k t := by
  have hR := (ode_Rt (k ^ 2 / 4) t ht).ofReal_comp
  have hJ := (ode_Jt (k ^ 2 / 4) t).ofReal_comp
  set c : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t)
      (((-(k ^ 2 / 4) * Rt (k ^ 2 / 4) t : ℝ) : ℂ) + c * ((-(k ^ 2 / 4) * Jt (k ^ 2 / 4) t : ℝ) : ℂ)) t := by
    have := hR.add (hJ.const_mul c)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Qp1, c, Pi.add_apply]; push_cast; ring
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (1 * Qp1 k t + (t : ℂ) * Qp2 k t) t :=
    ((hasDerivAt_id t).ofReal_comp).mul (hasDerivAt_Qp1 k t ht) |>.congr_deriv (by simp)
  have := h2.unique h1
  rw [one_mul] at this
  rw [this]
  simp only [Qp, c]; push_cast; ring

/-- the gradient of `Φ(·,z)` through the profile -/
lemma hasFDerivAt_phi_Qp (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => Phi k y z)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := by
  have hloc : (fun y' => Phi k y' z) =ᶠ[𝓝 x] fun y' => Qp k (‖y' - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with w hw
    exact phi_eq_Qp k hk w z hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖x - z‖ ^ 2)) ((fun y' : R2 => ‖y' - z‖ ^ 2) x) :=
    hasDerivAt_Qp k _ (by positivity)
  have hF0 := hPx.hasFDerivAt.comp x hN
  have hF : HasFDerivAt (fun y' => Qp k (‖y' - z‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := hF0
  exact hF.congr_of_eventuallyEq hloc

lemma fderiv_phi_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (fun y => Phi k y z) x u = ((2 * inner ℝ (x - z) u : ℝ) : ℂ) * Qp1 k (‖x - z‖ ^ 2) := by
  rw [(hasFDerivAt_phi_Qp k hk z x hx).fderiv]
  simp [inner_sub_left]; ring

lemma dip_eq (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    dipoleSource k z (pt 0 1) y = (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
  unfold dipoleSource
  rw [fderiv_phi_apply k hk z y hy, real_inner_comm, Complex.real_smul]

lemma hasFDerivAt_dipD (k : ℝ) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2))
      ((2 * inner ℝ (pt 0 1) (x - z)) •
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp2 k (‖x - z‖ ^ 2))).comp
            (2 • innerSL ℝ (x - z))) +
        ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))).smulRight (Qp1 k (‖x - z‖ ^ 2))) x := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hP := (hasDerivAt_Qp1 k _ (by positivity : (0 : ℝ) < ‖x - z‖ ^ 2)).hasFDerivAt.comp x hN
  have hc : HasFDerivAt (fun y : R2 => 2 * inner ℝ (pt 0 1 : R2) (y - z))
      ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))) x := by
    exact (((innerSL ℝ (pt 0 1 : R2)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)).const_mul 2).congr_fderiv (by ext u; simp)
  exact hc.smul hP

lemma fderiv_dip_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (dipoleSource k z (pt 0 1)) x u =
      (2 * inner ℝ (pt 0 1) (x - z)) • (Qp2 k (‖x - z‖ ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ)) +
        (2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (‖x - z‖ ^ 2) := by
  have hev : dipoleSource k z (pt 0 1) =ᶠ[𝓝 x]
      fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using dip_eq k hk z y hy
  rw [hev.fderiv_eq, (hasFDerivAt_dipD k z x hx).fderiv]
  simp
  left; rw [inner_sub_left]; push_cast; ring

lemma inner_e2_le (w : R2) : |inner ℝ (pt 0 1 : R2) w| ≤ ‖w‖ := by
  have h1 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]
  have := abs_real_inner_le_norm (pt 0 1 : R2) w
  rwa [h1, one_mul] at this

theorem dip_sommerfeld (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z x : R2, 1 ≤ ‖x - z‖ →
      ‖dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x (‖x - z‖⁻¹ • (x - z)) -
          Complex.I * k * dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  obtain ⟨Cs, hCs⟩ := phi_sommerfeld k hk
  refine ⟨6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1, fun z x hx => ?_⟩
  set r := ‖x - z‖ with hr
  have hr0 : 0 < r := by linarith
  have hxz : x ≠ z := fun h => by rw [hr, h, sub_self, norm_zero] at hx; linarith
  set a := r ^ (-(1 / 2 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have ha2 : a ^ 2 * r = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  have ha3 : r ^ (-(3 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hρ3 : (r ^ 2) ^ (-(3 / 4 : ℝ)) = a ^ 3 := by
    rw [← ha3, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  -- profile bounds
  have hQ1 : ‖Qp1 k (r ^ 2)‖ ≤ |C1| * a ^ 3 := by
    have := hC1 (r ^ 2) hr2; rw [hρ3] at this
    exact this.trans (by gcongr; exact le_abs_self C1)
  have hQ0 : ‖Qp k (r ^ 2)‖ ≤ |C0| * a := by
    have := (hC0 z x hx).1
    rw [phi_eq_Qp k hk x z hxz] at this
    exact this.trans (by gcongr; exact le_abs_self C0)
  have hode := ode_Qp k (r ^ 2) (by positivity)
  have hQ2 : r ^ 2 * ‖Qp2 k (r ^ 2)‖ ≤ k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3 := by
    have e : ((r ^ 2 : ℝ) : ℂ) * Qp2 k (r ^ 2) = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k (r ^ 2) - Qp1 k (r ^ 2) := by
      linear_combination hode
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  have hcz := inner_e2_le (x - z)
  have hdip : dipoleSource k z (pt 0 1) x = (2 * inner ℝ (pt 0 1) (x - z)) • Qp1 k (r ^ 2) :=
    dip_eq k hk z x hxz
  have hC1a : 0 ≤ |C1| := abs_nonneg _
  have hC0a : 0 ≤ |C0| := abs_nonneg _
  have hCsa : 0 ≤ |Cs| := abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hdip, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |inner ℝ (pt 0 1) (x - z)| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * r * (|C1| * a ^ 3) := by gcongr
      _ = 2 * |C1| * a * (a ^ 2 * r) := by ring
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by
          rw [ha2]
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by positivity
          nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [fderiv_dip_apply k hk z x hxz u]
    have hu := inner_e2_le u
    have hxu : |inner ℝ (x - z) u| ≤ r * ‖u‖ := by
      have := abs_real_inner_le_norm (x - z) u; rwa [← hr] at this
    have hu0 := norm_nonneg u
    rw [show ‖x - z‖ = r from rfl]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(2 * inner ℝ (pt 0 1 : R2) (x - z)) • (Qp2 k (r ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ))‖
        = 2 * |inner ℝ (pt 0 1 : R2) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) := by
      simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_two]
    have t2 : ‖(2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (r ^ 2)‖
        = 2 * |inner ℝ (pt 0 1 : R2) u| * ‖Qp1 k (r ^ 2)‖ := by
      simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_two]
    rw [t1, t2]
    have e1 : 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) ≤
        4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by
      have := norm_nonneg (Qp2 k (r ^ 2))
      calc 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|))
          ≤ 2 * r * (‖Qp2 k (r ^ 2)‖ * (2 * (r * ‖u‖))) := by gcongr
        _ = 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by ring
    have e2 : 2 * |inner ℝ (pt 0 1) u| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * ‖u‖ * (|C1| * a ^ 3) := by gcongr
    have ha3a : a ^ 3 ≤ a := by nlinarith
    have : 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ ≤ 4 * (k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3) * ‖u‖ := by
      gcongr
    nlinarith [mul_nonneg hC1a hu0, mul_nonneg (mul_nonneg hC1a hu0) ha0.le, mul_nonneg hCsa hu0,
      mul_nonneg (mul_nonneg hCsa hu0) ha0.le, mul_nonneg hu0 ha0.le, sq_nonneg k,
      mul_nonneg (mul_nonneg hC0a hu0) ha0.le, mul_nonneg hk.le hCsa]
  · set u : R2 := r⁻¹ • (x - z) with hu
    set p : ℝ := inner ℝ (pt 0 1 : R2) (x - z) with hp
    have hxu : inner ℝ (x - z) u = r := by
      rw [hu, inner_smul_right, real_inner_self_eq_norm_sq, ← hr]; field_simp
    have hpu : inner ℝ (pt 0 1 : R2) u = p / r := by
      rw [hu, inner_smul_right, ← hp]; field_simp
    have hS := hCs z x hx
    rw [show ‖x - z‖ = r from rfl, ← hu, ha3] at hS
    have hSv : fderiv ℝ (fun x' => Phi k x' z) x u - Complex.I * k * Phi k x z =
        ((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2) := by
      rw [fderiv_phi_apply k hk z x hxz u, phi_eq_Qp k hk x z hxz, show ‖x - z‖ = r from rfl, hxu]
    rw [hSv] at hS
    rw [ha3, fderiv_dip_apply k hk z x hxz u, hdip, show ‖x - z‖ = r from rfl, hxu, hpu]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hode' : Qp1 k (r ^ 2) + ((r : ℂ)) ^ 2 * Qp2 k (r ^ 2) = -((k : ℂ) ^ 2 / 4) * Qp k (r ^ 2) := by
      have := hode; push_cast at this ⊢; exact this
    have hid : (2 * p) • (Qp2 k (r ^ 2) * ((2 * r : ℝ) : ℂ)) + (2 * (p / r)) • Qp1 k (r ^ 2) -
        Complex.I * k * ((2 * p) • Qp1 k (r ^ 2)) =
        -(((2 * (p / r)) : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * (((p / r) : ℝ) : ℂ) *
          (((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)) := by
      have hRinv : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrc
      simp only [Complex.real_smul]
      push_cast
      simp only [div_eq_mul_inv]
      linear_combination (4 * (p : ℂ) * (r : ℂ)⁻¹) * hode' +
        (2 * Complex.I * k * (p : ℂ) * Qp1 k (r ^ 2) - 4 * (p : ℂ) * Qp2 k (r ^ 2) * (r : ℂ)) * hRinv +
        (-(k : ℂ) ^ 2 * (p : ℂ) * (r : ℂ)⁻¹ * Qp k (r ^ 2)) * Complex.I_sq
    rw [hid]
    have hc1 : |p / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hcz
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hk,
      one_mul, abs_mul, abs_two]
    have hS' : ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖ ≤ |Cs| * a ^ 3 :=
      hS.trans (by gcongr; exact le_abs_self Cs)
    have h3 : 0 ≤ a ^ 3 := by positivity
    calc 2 * |p / r| * ‖Qp1 k (r ^ 2)‖ + k * |p / r| *
          ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖
        ≤ 2 * 1 * (|C1| * a ^ 3) + k * 1 * (|Cs| * a ^ 3) := by gcongr
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a ^ 3 := by
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + 1) * a ^ 3 := by positivity
          nlinarith

/-- `Φ` depends only on the distance -/
lemma phi_congr_norm (k : ℝ) (a b c d : R2) (h : ‖a - b‖ = ‖c - d‖) : Phi k a b = Phi k c d := by
  unfold Phi; rw [h]

lemma norm_two_coords (a b c d : R2) (h0 : (a - b) 0 ^ 2 = (c - d) 0 ^ 2)
    (h1 : (a - b) 1 ^ 2 = (c - d) 1 ^ 2) : ‖a - b‖ = ‖c - d‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, h1]

/-- reflected dipole equals the upper dipole kernel -/
lemma dip_reflect (k : ℝ) (hk : 0 < k) (t h0 : ℝ) (y : R2) (hy : y ≠ pt t h0) :
    dipoleSource k (pt t (-h0)) (pt 0 1) (pt (y 0) (-(y 1))) = dPhi_dy2 k y (pt t h0) := by
  set z : R2 := pt t (-h0)
  set yr : R2 := pt (y 0) (-(y 1))
  have hyr : yr ≠ z := by
    intro he; apply hy
    have e0 := congrArg (fun w : R2 => w 0) he
    have e1 := congrArg (fun w : R2 => w 1) he
    simp [yr, z, pt] at e0 e1
    ext i; fin_cases i <;> simp [pt] <;> linarith
  have hD : DifferentiableAt ℝ (fun y' => Phi k y' z) yr := by
    have e1 : (fun y' => Phi k y' z) = fun y' => Phi k y' z := rfl
    exact ((phi_contDiffOn2 k hk.le z).differentiableOn (by norm_num) _ hyr).differentiableAt
      (isOpen_ne.mem_nhds hyr)
  have hL : HasDerivAt (fun s : ℝ => yr + s • (pt 0 1 : R2)) (pt 0 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (pt 0 1 : R2)).const_add yr
    simpa using this
  have h1 := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp)
  -- the same function along the line
  have hfun : ((fun y' => Phi k y' z) ∘ fun s : ℝ => yr + s • (pt 0 1 : R2)) =
      fun s => Phi k y (pt t (h0 + s)) := by
    funext s
    simp only [Function.comp_apply]
    apply phi_congr_norm
    apply norm_two_coords <;> simp [yr, z, pt] <;> ring
  rw [hfun] at h1
  have h2 : HasDerivAt (fun r => Phi k y (pt t r)) (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) h0 := by
    have h1' : HasDerivAt (fun s => Phi k y (pt t (h0 + s)))
        (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) (h0 - h0) := by rw [sub_self]; exact h1
    have := h1'.comp_sub_const h0 h0
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp
  unfold dPhi_dy2 dipoleSource
  have e0 : (pt t h0 : R2) 0 = t := by simp [pt]
  have e1 : (pt t h0 : R2) 1 = h0 := by simp [pt]
  rw [e0, e1, h2.deriv]

lemma dPhi_reflect (k : ℝ) (x : R2) (s h : ℝ) :
    dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) = -dPhi_dy2 k x (pt s h) := by
  unfold dPhi_dy2
  have e0 : (pt s (-h) : R2) 0 = s := by simp [pt]
  have e1 : (pt s (-h) : R2) 1 = -h := by simp [pt]
  have e0' : (pt s h : R2) 0 = s := by simp [pt]
  have e1' : (pt s h : R2) 1 = h := by simp [pt]
  rw [e0, e1, e0', e1']
  have hfun : (fun r => Phi k (pt (x 0) (-(x 1))) (pt s r)) = fun r => Phi k x (pt s (-r)) := by
    funext r; apply phi_congr_norm; apply norm_two_coords <;> simp [pt] <;> ring
  have hc := deriv_comp_neg (f := fun t => Phi k x (pt s t)) (x := -h)
  simp only [neg_neg] at hc
  rw [hfun, hc]

/-- the reproducing identity of the upward kernel -/
theorem kernel_upper (k : ℝ) (hk : 0 < k) (t h0 h : ℝ) (hh : h0 < h) (x : R2) (hx : h < x 1) :
    dPhi_dy2 k x (pt t h0) = 2 * ∫ s, dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0) := by
  set z : R2 := pt t (-h0) with hz
  set w := dipoleSource k z (pt 0 1) with hw
  have hz1 : z 1 = -h0 := by simp [z, pt]
  have hsub : {y : R2 | y 1 < z 1} ⊆ {y | y ≠ z} := fun y hy he => by
    simp only [mem_setOf_eq] at hy; rw [he] at hy; exact lt_irrefl _ hy
  have hv : ContDiffOn ℝ 2 w {y | y 1 < z 1} :=
    (((phi_contDiffOn3 k hk.le z).fderiv_of_isOpen isOpen_ne (m := 2) (by norm_num)).clm_apply
      contDiffOn_const).mono hsub
  have hH : IsHelmholtzOn {y | y 1 < z 1} k w := fun y hy => dh k hk.le z (pt 0 1) y (hsub hy)
  obtain ⟨C, hC⟩ := dip_sommerfeld k hk
  have hrep := halfplane_dprc_of_sommerfeld k hk (-h) z (by rw [hz1]; linarith) w hv hH
    ⟨C, fun y _ hy => hC z y hy⟩ (pt (x 0) (-(x 1))) (by show (pt (x 0) (-(x 1))) 1 < -h; simp [pt]; linarith)
  have hxy : x ≠ pt t h0 := fun he => by
    have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
  rw [← dip_reflect k hk t h0 x hxy]
  rw [show dipoleSource k (pt t (-h0)) (pt 0 1) (pt (x 0) (-(x 1))) = w (pt (x 0) (-(x 1))) from rfl, hrep]
  have hint : ∀ s, dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) * w (pt s (-h)) =
      -(dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := fun s => by
    rw [dPhi_reflect]
    have hs : pt s h ≠ pt t h0 := fun he => by
      have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
    have := dip_reflect k hk t h0 (pt s h) hs
    have e : pt ((pt s h : R2) 0) (-((pt s h : R2) 1)) = pt s (-h) := by simp [pt]
    rw [e] at this
    rw [hw, this]; ring
  simp_rw [hint, integral_neg]; ring

lemma Qp1_contOn (k : ℝ) : ContinuousOn (Qp1 k) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
  have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))

/-- the upward kernel, explicitly -/
lemma Kup_eq (k : ℝ) (hk : 0 < k) (y : R2) (t h0 : ℝ) (hy : h0 < y 1) :
    dPhi_dy2 k y (pt t h0) = -(2 * ((y 1 - h0 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (y 1 - h0) ^ 2)) := by
  have h1 := dPhi_reflect k y t h0
  have h2 := dPhi_dy2_eq k hk (pt (y 0) (-(y 1))) (-h0) t (by simp [pt]; linarith)
  rw [h1] at h2
  have e0 : (pt (y 0) (-(y 1)) : R2) 0 = y 0 := by simp [pt]
  have e1 : (pt (y 0) (-(y 1)) : R2) 1 = -(y 1) := by simp [pt]
  rw [e0, e1] at h2
  have : dPhi_dy2 k y (pt t h0) = -(2 * ((-h0 - -y 1 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (-y 1 - -h0) ^ 2)) := by
    linear_combination -h2
  rw [this]; congr 3
  · push_cast; ring
  · ring

lemma Qp1_integrable (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) (c : ℝ) :
    Integrable (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) := by
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hcont : Continuous (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) :=
    (Qp1_contOn k).comp_continuous (by fun_prop) (fun s => by
      show (0 : ℝ) < (c - s) ^ 2 + d ^ 2; positivity)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := c - 1) (b := c + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hg : Integrable (fun s : ℝ => (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).comp_sub_right c
  refine (hg.const_mul (|M0| * 4 + |C1| * 4)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hb0 : 0 < 1 + ‖s - c‖ := by positivity
  have hp : 0 < (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hb0 _
  by_cases hs : |s - c| ≤ 1
  · have hmem : s ∈ Icc (c - 1) (c + 1) := by
      rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
    have h1 := hM0 s hmem
    have h2 : (1 / 4 : ℝ) ≤ (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      refine le_trans ?_ this
      rw [show (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 ^ (3 / 2 : ℝ)) by
        rw [Real.rpow_neg (by norm_num), one_div]]
      have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ |M0| := h1.trans (le_abs_self _)
      _ ≤ |M0| * 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by nlinarith [abs_nonneg M0]
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          gcongr; linarith [abs_nonneg C1]
  · push_neg at hs
    have hρ : 1 ≤ (c - s) ^ 2 + d ^ 2 := by
      have : 1 ≤ (s - c) ^ 2 := by nlinarith [abs_nonneg (s - c), sq_abs (s - c)]
      nlinarith [sq_nonneg d]
    have h1 := hC1 _ hρ
    -- `ρ^{-3/4} ≤ |s-c|^{-3/2} ≤ 4 (1+|s-c|)^{-3/2}`
    have hsc : 0 < |s - c| := by linarith
    have hA : ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) ≤ |s - c| ^ (-(3 / 2 : ℝ)) := by
      have hle : |s - c| ^ 2 ≤ (c - s) ^ 2 + d ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg d]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]; norm_num
    have hB : |s - c| ^ (-(3 / 2 : ℝ)) ≤ 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 * |s - c| := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) hsc.le] at this
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 ≥ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      have hq : 0 ≤ |s - c| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by
          have h0 : 0 ≤ ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
          calc C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ))
              ≤ |C1| * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr; exact le_abs_self C1
            _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by gcongr; exact hA.trans hB
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          nlinarith [abs_nonneg M0, abs_nonneg C1]

lemma memLp_top_ae_bound {φ : ℝ → ℂ} (hφ : MemLp φ ⊤ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume, ‖φ t‖ ≤ M := by
  refine ⟨(eLpNormEssSup φ volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup φ volume ≠ ⊤ := by
    have := hφ.2; rw [eLpNorm_exponent_top] at this; exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with t ht
  rw [← ofReal_norm_eq_enorm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht

set_option maxHeartbeats 1000000 in
/-- raising the height of the UPRC representation: (iii) ⇒ (iv) of Lemma 2.4 -/
theorem uprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ)
    (hrep : ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h0 < h) :
    ∀ x ∈ Uplus h, v x = 2 * ∫ s, dPhi_dy2 k x (pt s h) * v (pt s h) := by
  intro x hx
  have hx1 : h < x 1 := hx
  set d := h - h0 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set A : ℝ → ℂ := fun s => dPhi_dy2 k x (pt s h) with hA
  set B : ℝ → ℝ → ℂ := fun s t => dPhi_dy2 k (pt s h) (pt t h0) with hB
  have hAe : ∀ s, A s = -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) := fun s =>
    Kup_eq k hk x s h hx1
  have hBe : ∀ s t, B s t = -(2 * ((d : ℝ) : ℂ) * Qp1 k ((s - t) ^ 2 + d ^ 2)) := fun s t => by
    have := Kup_eq k hk (pt s h) t h0 (by simp [pt]; linarith)
    simp only [hB]; rw [this]; simp [pt, hd]
  have hQc := Qp1_contOn k
  have hAc : Continuous A := by
    have : Continuous fun s : ℝ => -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun s => by
        show (0 : ℝ) < _; nlinarith [sq_nonneg (x 0 - s), sq_pos_of_pos (sub_pos.mpr hx1)])).neg
    exact this.congr fun s => (hAe s).symm
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => -(2 * ((d : ℝ) : ℂ) * Qp1 k ((p.1 - p.2) ^ 2 + d ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun p => by
        show (0 : ℝ) < _; positivity)).neg
    exact this.congr fun p => (hBe p.1 p.2).symm
  have hAi : Integrable A := by
    have := (Qp1_integrable k hk (x 1 - h) (by linarith) (x 0)).const_mul (-(2 * ((x 1 - h : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [hAe]; ring
  set g : ℝ → ℝ := fun u => ‖-(2 * ((d : ℝ) : ℂ) * Qp1 k (u ^ 2 + d ^ 2))‖ with hg
  have hgi : Integrable g := by
    have := ((Qp1_integrable k hk d hd0 0).const_mul (-(2 * ((d : ℝ) : ℂ)))).norm
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp [hg]
  have hBi : ∀ s, Integrable (fun t => B s t) := fun s => by
    have := (Qp1_integrable k hk d hd0 s).const_mul (-(2 * ((d : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hBe]; ring
  set I0 := ∫ u, g u with hI0
  have hBint : ∀ s, ∫ t, ‖B s t‖ = I0 := fun s => by
    have : (fun t => ‖B s t‖) = fun t => g (s - t) := by funext t; simp only [hBe, hg]
    rw [this, integral_sub_left_eq_self (fun u => g u) volume s]
  obtain ⟨M, hM0, hM⟩ := memLp_top_ae_bound hφ
  -- integrability on the product
  set G : ℝ × ℝ → ℂ := fun p => A p.1 * B p.1 p.2 * φ p.2 with hG
  set H : ℝ × ℝ → ℝ := fun p => M * ‖A p.1‖ * ‖B p.1 p.2‖ with hH
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    ((continuous_const.mul (hAc.comp continuous_fst).norm).mul hBc.norm).aestronglyMeasurable
  have hHi : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff hHm]
    refine ⟨Eventually.of_forall fun s => ((hBi s).norm.const_mul (M * ‖A s‖)), ?_⟩
    have : (fun s => ∫ t, ‖H (s, t)‖) = fun s => M * ‖A s‖ * I0 := by
      funext s
      have e : (fun t => ‖H (s, t)‖) = fun t => M * ‖A s‖ * ‖B s t‖ := by
        funext t; simp only [hH, norm_mul, Real.norm_eq_abs, abs_norm, abs_of_nonneg hM0]
      rw [e, integral_const_mul, hBint]
    rw [this]
    exact (hAi.norm.const_mul M).mul_const I0
  have hGm : AEStronglyMeasurable G (volume.prod volume) :=
    ((hAc.comp continuous_fst).aestronglyMeasurable.mul hBc.aestronglyMeasurable).mul
      (hφ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hGi : Integrable G (volume.prod volume) := by
    refine hHi.mono' hGm ?_
    have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hM
    filter_upwards [this] with p hp
    simp only [hG, hH, norm_mul]
    have := norm_nonneg (A p.1); have := norm_nonneg (B p.1 p.2)
    nlinarith [mul_nonneg (norm_nonneg (A p.1)) (norm_nonneg (B p.1 p.2))]
  -- the computation
  rw [hrep x (show h0 < x 1 by linarith)]
  have hker : ∀ t, dPhi_dy2 k x (pt t h0) * φ t = ∫ s, 2 * G (s, t) := fun t => by
    rw [kernel_upper k hk t h0 h hh x hx1]
    have e : (fun s => 2 * G (s, t)) =
        fun s => (2 * φ t) * (dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := by
      funext s; simp only [hG, hA, hB]; ring
    rw [e, integral_const_mul]; ring
  simp_rw [hker, integral_const_mul]
  have hswap := integral_integral_swap (f := fun s t => G (s, t)) hGi
  rw [← hswap, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show 2 * ∫ t, G (s, t) = A s * v (pt s h)
  rw [hrep (pt s h) (by show h0 < (pt s h : R2) 1; simp [pt]; exact hh)]
  have e : (fun t => G (s, t)) = fun t => A s * (dPhi_dy2 k (pt s h) (pt t h0) * φ t) := by
    funext t; simp only [hG, hB]; ring
  rw [e, integral_const_mul]; ring



end RLU

end






























end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLU.uprc_raise := @RSSD.RLU.uprc_raise
