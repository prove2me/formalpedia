-- Prove2me | solution 1 for RSSD.RLM.dir_rep
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:16.834719+00:00
-- url     : https://prove2.me/submissions/9e920d88-f271-4031-80c1-96b62a85e5bf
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

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace RLM










lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]


end RLM

namespace RLM




lemma hasFDerivAt_d {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {y : R2} (hy : y ∈ U) (a : R2) :
    HasFDerivAt (fun y => fderiv ℝ V y a) ((fderiv ℝ (fderiv ℝ V) y).flip a) y := by
  have ddv : DifferentiableAt ℝ (fderiv ℝ V) y :=
    ((hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt
      (hU.mem_nhds hy)
  have := ddv.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  simpa using this


lemma d_contDiffOn {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U) (a : R2) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ V y a) U :=
  (hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const





lemma green_div {U : Set R2} (hU : IsOpen U) {k : ℝ} {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) (y : R2) (hy : y ∈ U) :
    fderiv ℝ (GF V W (pt 1 0)) y (pt 1 0) + fderiv ℝ (GF V W (pt 0 1)) y (pt 0 1) = 0 := by
  have hn := hU.mem_nhds hy
  have dV : DifferentiableAt ℝ V y := (hV.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dW : DifferentiableAt ℝ W y := (hW.differentiableOn (by norm_num) y hy).differentiableAt hn
  have h1 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 1 0))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 1 0)))
  have h2 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 0 1))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 0 1)))
  rw [HasFDerivAt.fderiv (f := GF V W (pt 1 0)) h1, HasFDerivAt.fderiv (f := GF V W (pt 0 1)) h2]
  have hv := hVH y hy
  have hw := hWH y hy
  rw [lap_eq] at hv hw
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination (V y) * hw - (W y) * hv



lemma GF_cd {U : Set R2} (hU : IsOpen U) {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) (u : R2) : ContDiffOn ℝ 1 (GF V W u) U :=
  ((hV.of_le (by norm_num)).mul (d_contDiffOn hU hW _)).sub ((hW.of_le (by norm_num)).mul (d_contDiffOn hU hV _))

end RLM

end


section

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



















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








lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring








lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [RSSD.Dco]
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
  simp only [RSSD.Sh, pow_succ]; ring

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
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s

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







open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY


lemma ode_Q (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (-(c4 k) * Qp k t) t := by
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h := ((ode_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((ode_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul β)
  have e : (fun t : ℝ => (t : ℂ) * Qp1 k t) =
      fun t => ((t * R1t (k ^ 2 / 4) t : ℝ) : ℂ) + β * ((t * J1t (k ^ 2 / 4) t : ℝ) : ℂ) := by
    funext t; simp only [Qp1, β]; push_cast; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Qp, β, c4]; push_cast; ring

lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

lemma dQ1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Q2 k t) t := by
  have h := (ode_Q k t ht).div (hasDerivAt_ofReal_id t) (by exact_mod_cast ht.ne')
  have hev : (fun s : ℝ => (s : ℂ) * Qp1 k s / (s : ℂ)) =ᶠ[𝓝 t] Qp1 k := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Q2]; field_simp; ring

lemma step (k t : ℝ) (ht : 0 < t) (μ : ℂ) (u v : ℝ → ℂ) (u' v' : ℂ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (-μ * u s - c4 k * v s) / (s : ℂ))
      (((-μ * u' - c4 k * v') - (-μ * u t - c4 k * v t) / (t : ℂ)) / (t : ℂ)) t := by
  have h := ((hu.const_mul (-μ)).sub (hv.const_mul (c4 k))).div (hasDerivAt_ofReal_id t)
    (by exact_mod_cast ht.ne')
  refine h.congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Pi.sub_apply]
  field_simp

lemma dQ2 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q2 k) (Q3 k t) t := by
  have h := step k t ht 1 (Qp1 k) (Qp k) _ _ (dQ1 k t ht) (hasDerivAt_Qp k t ht.ne')
  have e : (fun s : ℝ => (-(1 : ℂ) * Qp1 k s - c4 k * Qp k s) / (s : ℂ)) = Q2 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ) = Q2 k t := rfl
  rw [e2]; simp only [Q3]; ring

lemma dQ3 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q3 k) (Q4 k t) t := by
  have h := step k t ht 2 (Q2 k) (Qp1 k) _ _ (dQ2 k t ht) (dQ1 k t ht)
  have e : (fun s : ℝ => (-(2 : ℂ) * Q2 k s - c4 k * Qp1 k s) / (s : ℂ)) = Q3 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ) = Q3 k t := rfl
  rw [e2]; simp only [Q4]; ring



end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering


end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace RLM

lemma hasFDerivAt_Qpn (k : ℝ) (x : R2) (hx : x ≠ 0) :
    HasFDerivAt (fun x' : R2 => Qp k (‖x'‖ ^ 2))
      ((innerSL ℝ x).smulRight (2 * Qp1 k (‖x‖ ^ 2))) x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 := HasFDerivAt.comp x (hasDerivAt_Qp k _ hs).hasFDerivAt (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  ring

lemma radial (k : ℝ) (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
    ‖Qp k (r ^ 2)‖ ≤ C * r ^ (-(1/2:ℝ)) ∧
    ‖2 * (r : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖ ≤ C * r ^ (-(3/2:ℝ)) := by
  obtain ⟨C1, hC1⟩ := phi_decay k hk
  obtain ⟨C2, hC2⟩ := phi_sommerfeld k hk
  refine ⟨|C1| + |C2|, by positivity, fun r hr => ?_⟩
  have r0 : 0 < r := by linarith
  set x : R2 := pt r 0 with hx
  have nx : ‖x‖ = r := by
    rw [hx, EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos r0]
  have nx0 : ‖x - 0‖ = r := by rw [sub_zero, nx]
  have x0 : x ≠ 0 := by intro h; rw [h, norm_zero] at nx; linarith
  have hphi : ∀ y : R2, y ≠ 0 → Phi k y 0 = Qp k (‖y‖ ^ 2) := by
    intro y hy; rw [phi_eq_Qp k hk y 0 hy, sub_zero]
  have hev : (fun x' => Phi k x' 0) =ᶠ[𝓝 x] fun x' : R2 => Qp k (‖x'‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds x0] with y hy using hphi y hy
  have hF : fderiv ℝ (fun x' => Phi k x' 0) x = (innerSL ℝ x).smulRight (2 * Qp1 k (‖x‖ ^ 2)) := by
    rw [hev.fderiv_eq]; exact (hasFDerivAt_Qpn k x x0).fderiv
  have hd := (hC1 0 x (by rw [nx0]; exact hr)).1
  have hs := hC2 0 x (by rw [nx0]; exact hr)
  rw [nx0, hphi x x0, nx] at hd
  rw [hF, hphi x x0, nx] at hs
  have hν : ‖x - 0‖⁻¹ • (x - 0) = pt 1 0 := by
    rw [nx0, sub_zero, hx]; ext i; fin_cases i <;> simp [pt, r0.ne']
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at hs
  have hin : inner ℝ x (‖x - 0‖⁻¹ • (x - 0)) = r := by
    rw [nx0, sub_zero, inner_smul_right, real_inner_self_eq_norm_sq, nx]; field_simp
  rw [hin, nx0] at hs
  have rp1 : 0 ≤ r ^ (-(1/2:ℝ)) := by positivity
  have rp3 : 0 ≤ r ^ (-(3/2:ℝ)) := by positivity
  constructor
  · calc _ ≤ C1 * r ^ (-(1/2:ℝ)) := hd
      _ ≤ (|C1| + |C2|) * r ^ (-(1/2:ℝ)) := by gcongr; linarith [le_abs_self C1, abs_nonneg C2]
  · calc _ = ‖(r • (2 * Qp1 k (r ^ 2)) : ℂ) - Complex.I * k * Qp k (r ^ 2)‖ := by
          rw [Complex.real_smul]; ring_nf
      _ ≤ C2 * r ^ (-(3/2:ℝ)) := hs
      _ ≤ (|C1| + |C2|) * r ^ (-(3/2:ℝ)) := by gcongr; linarith [le_abs_self C2, abs_nonneg C1]









lemma coord1_le (z : R2) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0)]



end RLM

end



section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

attribute [local instance] instNACG_CLM2'

namespace LPG

attribute [local instance] instBS2



variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]






lemma integrable_wt (s : ℝ) : Integrable (wt s) volume := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  have h2 := h.comp_sub_right s
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [wt, Real.norm_eq_abs, abs_sub_comm t s]

lemma wt_nonneg (s t : ℝ) : 0 ≤ wt s t := by unfold wt; positivity






end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM


lemma Qp1_cd (k : ℝ) : ContDiffOn ℝ 2 (Qp1 k) (Set.Ioi 0) := by
  have o := isOpen_Ioi (a := (0:ℝ))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ1 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e1 : Set.EqOn (deriv (Qp1 k)) (PDY.Q2 k) (Set.Ioi 0) := fun t ht => (PDY.dQ1 k t ht).deriv
  refine ContDiffOn.congr ?_ e1
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ2 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e2 : Set.EqOn (deriv (PDY.Q2 k)) (PDY.Q3 k) (Set.Ioi 0) := fun t ht => (PDY.dQ2 k t ht).deriv
  refine ContDiffOn.congr ?_ e2
  rw [contDiffOn_zero]
  exact fun t ht => (PDY.dQ3 k t ht).continuousAt.continuousWithinAt










lemma line_cont' (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop











end RLM

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM






lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp













lemma unit_e (a b : ℝ) (ha : |a| + |b| ≤ 1) : ‖(pt a b : R2)‖ ≤ 1 := (norm_pt_le a b).trans ha


end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

/-- Divergence theorem on a rectangle `[a,b] × [0,1]` using only the two partial derivatives. -/
lemma rect_div (a b : ℝ) (hab : a ≤ b) (Gs Gt ds dt : ℝ → ℝ → ℂ)
    (h1 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => Gs s τ) (ds s τ) s)
    (h2 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, HasDerivAt (fun τ => Gt s τ) (dt s τ) τ)
    (c1 : ContinuousOn (Function.uncurry ds) (Icc a b ×ˢ Icc 0 1))
    (c2 : ContinuousOn (Function.uncurry dt) (Icc a b ×ˢ Icc 0 1))
    (h0 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, ds s τ + dt s τ = 0) :
    (∫ τ in (0:ℝ)..1, (Gs b τ - Gs a τ)) + ∫ s in a..b, (Gt s 1 - Gt s 0) = 0 := by
  have u01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have uab : uIcc a b = Icc a b := uIcc_of_le hab
  have cs : ∀ τ ∈ Icc (0:ℝ) 1, ContinuousOn (fun s => ds s τ) (Icc a b) := fun τ hτ =>
    c1.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun s hs => ⟨hs, hτ⟩)
  have ct : ∀ s ∈ Icc a b, ContinuousOn (fun τ => dt s τ) (Icc 0 1) := fun s hs =>
    c2.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun τ hτ => ⟨hs, hτ⟩)
  have e1 : ∀ τ ∈ uIcc (0:ℝ) 1, Gs b τ - Gs a τ = ∫ s in a..b, ds s τ := by
    intro τ hτ; rw [u01] at hτ
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => h1 s (uab ▸ hs) τ hτ)
      ((cs τ hτ).intervalIntegrable_of_Icc hab)).symm
  have e2 : ∀ s ∈ uIcc a b, Gt s 1 - Gt s 0 = -∫ τ in (0:ℝ)..1, ds s τ := by
    intro s hs; rw [uab] at hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => h2 s hs τ (u01 ▸ hτ))
      ((ct s hs).intervalIntegrable_of_Icc zero_le_one), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    have := h0 s hs τ (u01 ▸ hτ); linear_combination this
  rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_neg, MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · ring
  · have c1' : ContinuousOn (Function.uncurry fun τ s => ds s τ) (Icc 0 1 ×ˢ Icc a b) :=
      c1.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
    refine (c1'.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le hab, uIoc_of_le zero_le_one]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma clm_pt (L : R2 →L[ℝ] ℂ) (x y : ℝ) :
    L (pt x y) = (x : ℂ) * L (pt 1 0) + (y : ℂ) * L (pt 0 1) := by
  rw [pt_dec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

lemma hasDerivAt_pt (x y : ℝ → ℝ) (x' y' t : ℝ) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (pt (x t) (y t) : R2)) (pt x' y') t := by
  have e : (fun t => (pt (x t) (y t) : R2)) = fun t => x t • pt 1 0 + y t • pt 0 1 := by
    funext t; exact pt_dec _ _
  rw [e, pt_dec x' y']; exact (hx.smul_const (pt 1 0 : R2)).add (hy.smul_const (pt 0 1 : R2))

lemma tau_sub (F : ℝ → ℂ) (c d : ℝ) :
    ∫ τ in (0:ℝ)..1, ((c : ℝ) : ℂ) * F (d + c * τ) = ∫ y in d..d + c, F y := by
  have := intervalIntegral.smul_integral_comp_add_mul (f := F) (a := (0:ℝ)) (b := 1) c d
  rw [mul_zero, add_zero, mul_one] at this
  rw [← this, intervalIntegral.integral_const_mul, Complex.real_smul]

/-- Divergence theorem (zero flux) for a divergence-free C¹ field on the region between the
graph of a C¹ function `g` and the line `x₂ = H`, over `a ≤ x₁ ≤ b`. -/
theorem graph_div (g g' : ℝ → ℝ) (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (a b H : ℝ) (hab : a ≤ b) (hgH : ∀ s ∈ Icc a b, g s ≤ H) (U : Set R2) (hU : IsOpen U)
    (hK : ∀ s ∈ Icc a b, ∀ y, g s ≤ y → y ≤ H → (pt s y : R2) ∈ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hdiv : ∀ x ∈ U, fderiv ℝ P x (pt 1 0) + fderiv ℝ Q x (pt 0 1) = 0) :
    (∫ y in g b..H, P (pt b y)) - (∫ y in g a..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
      ∫ s in a..b, (Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s))) = 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  set T : ℝ → ℝ → R2 := fun s τ => pt s (g s + (H - g s) * τ) with hT
  set R := Icc a b ×ˢ Icc (0:ℝ) 1
  have TU : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, T s τ ∈ U := by
    intro s hs τ hτ
    have h0 : 0 ≤ H - g s := by linarith [hgH s hs]
    exact hK s hs _ (by nlinarith [mul_nonneg h0 hτ.1]) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 hτ.2)])
  have TUR : MapsTo (fun p : ℝ × ℝ => T p.1 p.2) R U := fun p hp => TU p.1 hp.1 p.2 hp.2
  have Tc : Continuous fun p : ℝ × ℝ => T p.1 p.2 := by
    have e : (fun p : ℝ × ℝ => T p.1 p.2) =
        fun p => p.1 • (pt 1 0 : R2) + (g p.1 + (H - g p.1) * p.2) • (pt 0 1 : R2) :=
      funext fun p => pt_dec _ _
    rw [e]; fun_prop
  have dP : ∀ x ∈ U, HasFDerivAt P (fderiv ℝ P x) x := fun x hx =>
    ((hP.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have dQ : ∀ x ∈ U, HasFDerivAt Q (fderiv ℝ Q x) x := fun x hx =>
    ((hQ.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have cP : ContinuousOn (fun p : ℝ × ℝ => P (T p.1 p.2)) R := hP.continuousOn.comp Tc.continuousOn TUR
  have cQ : ContinuousOn (fun p : ℝ × ℝ => Q (T p.1 p.2)) R := hQ.continuousOn.comp Tc.continuousOn TUR
  have cDP : ∀ e : R2, ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ P (T p.1 p.2) e) R := fun e =>
    ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp Tc.continuousOn TUR).clm_apply continuousOn_const
  have cDQ : ∀ e : R2, ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ Q (T p.1 p.2) e) R := fun e =>
    ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp Tc.continuousOn TUR).clm_apply continuousOn_const
  have cR : ∀ F : ℝ × ℝ → ℝ, Continuous F → ContinuousOn (fun p => ((F p : ℝ) : ℂ)) R := fun F hF =>
    (Complex.continuous_ofReal.comp hF).continuousOn
  set Gs : ℝ → ℝ → ℂ := fun s τ => ((H - g s : ℝ) : ℂ) * P (T s τ)
  set Gt : ℝ → ℝ → ℂ := fun s τ => Q (T s τ) - ((g' s * (1 - τ) : ℝ) : ℂ) * P (T s τ)
  set ds : ℝ → ℝ → ℂ := fun s τ => ((-g' s : ℝ) : ℂ) * P (T s τ) + ((H - g s : ℝ) : ℂ) *
    (fderiv ℝ P (T s τ) (pt 1 0) + ((g' s * (1 - τ) : ℝ) : ℂ) * fderiv ℝ P (T s τ) (pt 0 1))
  set dt : ℝ → ℝ → ℂ := fun s τ => ((H - g s : ℝ) : ℂ) * fderiv ℝ Q (T s τ) (pt 0 1) -
    ((-g' s : ℝ) : ℂ) * P (T s τ) -
    ((g' s * (1 - τ) : ℝ) : ℂ) * (((H - g s : ℝ) : ℂ) * fderiv ℝ P (T s τ) (pt 0 1))
  have key := rect_div a b hab Gs Gt ds dt ?_ ?_ ?_ ?_ ?_
  · have bI : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have aI : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have iτ : ∀ c ∈ Icc a b, IntervalIntegrable (fun τ => Gs c τ) volume 0 1 := fun c hc =>
      (continuousOn_const.mul (cP.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun τ hτ => ⟨hc, hτ⟩))).intervalIntegrable_of_Icc zero_le_one
    have gc : Continuous fun s => (pt s (g s) : R2) := by
      have e : (fun s => (pt s (g s) : R2)) = fun s => s • (pt 1 0 : R2) + g s • (pt 0 1 : R2) :=
        funext fun s => pt_dec _ _
      rw [e]; fun_prop
    have iQ : IntervalIntegrable (fun s => Q (pt s H)) volume a b :=
      (hQ.continuousOn.comp (line_cont' H).continuousOn
        (fun s hs => hK s hs H (hgH s hs) le_rfl)).intervalIntegrable_of_Icc hab
    have gU : MapsTo (fun s => (pt s (g s) : R2)) (Icc a b) U := fun s hs =>
      hK s hs (g s) le_rfl (hgH s hs)
    have iB : IntervalIntegrable (fun s => Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s))) volume a b :=
      ((hQ.continuousOn.comp gc.continuousOn gU).sub
        ((Complex.continuous_ofReal.comp hg').continuousOn.mul
          (hP.continuousOn.comp gc.continuousOn gU))).intervalIntegrable_of_Icc hab
    have eG1 : ∀ s, Gt s 1 = Q (pt s H) := fun s => by
      simp only [Gt, T]; rw [show g s + (H - g s) * 1 = H by ring]; simp
    have eG0 : ∀ s, Gt s 0 = Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s)) := fun s => by
      simp only [Gt, T, mul_zero, add_zero, sub_zero, mul_one]
    have A : ∀ c, ∫ τ in (0:ℝ)..1, Gs c τ = ∫ y in g c..H, P (pt c y) := fun c => by
      have := tau_sub (fun y => P (pt c y)) (H - g c) (g c)
      rw [show g c + (H - g c) = H by ring] at this; exact this
    simp_rw [eG1, eG0] at key
    rw [intervalIntegral.integral_sub (iτ b bI) (iτ a aI), intervalIntegral.integral_sub iQ iB,
      A, A] at key
    linear_combination key
  · intro s hs τ hτ
    have hTd : HasDerivAt (fun s => T s τ) (pt 1 (g' s * (1 - τ))) s := by
      refine hasDerivAt_pt (fun s => s) (fun s => g s + (H - g s) * τ) 1 _ s (hasDerivAt_id s) ?_
      exact ((hg s).add (((hasDerivAt_const s H).sub (hg s)).mul_const τ)).congr_deriv (by ring)
    have h1 := (dP _ (TU s hs τ hτ)).comp_hasDerivAt s hTd
    have h2 := (((hasDerivAt_const s H).sub (hg s)).ofReal_comp).mul h1
    refine h2.congr_deriv ?_
    simp only [ds, Function.comp_apply, clm_pt _ 1 (g' s * (1 - τ)), Pi.sub_apply]; push_cast; ring
  · intro s hs τ hτ
    have hTd : HasDerivAt (fun τ => T s τ) (pt 0 (H - g s)) τ := by
      refine hasDerivAt_pt (fun _ => s) (fun τ => g s + (H - g s) * τ) 0 _ τ (hasDerivAt_const τ s) ?_
      exact (((hasDerivAt_id τ).const_mul (H - g s)).const_add (g s)).congr_deriv (by ring)
    have h1 := (dQ _ (TU s hs τ hτ)).comp_hasDerivAt τ hTd
    have h2 := (dP _ (TU s hs τ hτ)).comp_hasDerivAt τ hTd
    have h3 := ((((hasDerivAt_const τ (1:ℝ)).sub (hasDerivAt_id τ)).const_mul (g' s)).ofReal_comp).mul h2
    refine (h1.sub h3).congr_deriv ?_
    simp only [dt, Function.comp_apply, clm_pt _ 0 (H - g s), Pi.sub_apply, id]; push_cast; ring
  · exact ((cR (fun p => -g' p.1) (by fun_prop)).mul cP).add
      ((cR (fun p => H - g p.1) (by fun_prop)).mul ((cDP _).add
        ((cR (fun p => g' p.1 * (1 - p.2)) (by fun_prop)).mul (cDP _))))
  · exact (((cR (fun p => H - g p.1) (by fun_prop)).mul (cDQ _)).sub
      ((cR (fun p => -g' p.1) (by fun_prop)).mul cP)).sub
      ((cR (fun p => g' p.1 * (1 - p.2)) (by fun_prop)).mul
        ((cR (fun p => H - g p.1) (by fun_prop)).mul (cDP _)))
  · intro s hs τ hτ
    have := hdiv _ (TU s hs τ hτ)
    simp only [ds, dt]
    linear_combination ((H - g s : ℝ) : ℂ) * this




end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma f_le_fsup (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (s : ℝ) : f s ≤ fsup f := by
  obtain ⟨C, hC⟩ := hf.2.2.1
  exact le_ciSup ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩ s

lemma f_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : Continuous f := hf.1.continuous

lemma pt0 (s y : ℝ) : (pt s y : R2) 0 = s := by simp [pt]
lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]

lemma open_band (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) :
    IsOpen {x : R2 | f (x 0) < x 1 ∧ x 1 < h} := by
  have c0 : Continuous fun x : R2 => x 0 := by fun_prop
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  exact (isOpen_lt ((f_cont f hf).comp c0) c1).inter (isOpen_lt c1 continuous_const)

lemma band_sub (f : ℝ → ℝ) (h : ℝ) :
    {x : R2 | f (x 0) < x 1 ∧ x 1 < h} ⊆ stripPlus f h := fun x hx =>
  ⟨subset_closure (show x ∈ Dplus f from hx.1), fun hu => by
    simp only [Uplus, mem_setOf_eq] at hu; linarith [hx.2]⟩

lemma mem_int (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h s y : ℝ) (h1 : f s < y) (h2 : y < h) :
    (pt s y : R2) ∈ interior (stripPlus f h) :=
  interior_maximal (band_sub f h) (open_band f hf h) ⟨by rw [pt0, pt1]; exact h1, by rw [pt1]; exact h2⟩

lemma path_tendsto (f : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun ε : ℝ => (pt s (f s + ε) : R2)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
  have c : Continuous fun ε : ℝ => (pt s (f s + ε) : R2) := by
    have e : (fun ε : ℝ => (pt s (f s + ε) : R2)) = fun ε => s • (pt 1 0 : R2) + (f s + ε) • (pt 0 1 : R2) :=
      funext fun ε => pt_dec _ _
    rw [e]; fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [gpt] using this

lemma ev_band (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f s < f s + ε ∧ f s + ε < h := by
  have hs := f_le_fsup f hf s
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < h - f s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
  exact ⟨by linarith [show (0:ℝ) < ε from h2], by linarith⟩

lemma gpt_strip (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    gpt f s ∈ stripPlus f h := by
  refine ⟨mem_closure_of_tendsto (path_tendsto f s) ?_, fun hu => ?_⟩
  · filter_upwards [ev_band f hf h hh s] with ε hε
    show f ((pt s (f s + ε) : R2) 0) < (pt s (f s + ε) : R2) 1
    rw [pt0, pt1]; exact hε.1
  · simp only [Uplus, mem_setOf_eq, gpt, pt1] at hu; linarith [f_le_fsup f hf s]

lemma lim_bdry {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ)
    (hh : fsup f < h) (F : R2 → E) (hF : ContinuousOn F (stripPlus f h)) (s : ℝ) :
    Tendsto (fun ε : ℝ => F (pt s (f s + ε))) (𝓝[>] 0) (𝓝 (F (gpt f s))) := by
  refine (hF _ (gpt_strip f hf h hh s)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨path_tendsto f s, ?_⟩)
  filter_upwards [ev_band f hf h hh s] with ε hε
  exact band_sub f h ⟨by rw [pt0, pt1]; exact hε.1, by rw [pt1]; exact hε.2⟩


lemma ev_unif (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, f s < f s + ε ∧ f s + ε < h := by
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < h - fsup f :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2 s
  have := f_le_fsup f hf s
  exact ⟨by linarith [show (0:ℝ) < ε from h2], by linarith⟩

lemma path_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (ε : ℝ) :
    Continuous fun s : ℝ => (pt s (f s + ε) : R2) := by
  have := f_cont f hf
  have e : (fun s : ℝ => (pt s (f s + ε) : R2)) = fun s => s • (pt 1 0 : R2) + (f s + ε) • (pt 0 1 : R2) :=
    funext fun s => pt_dec _ _
  rw [e]; fun_prop

lemma gpt_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : Continuous (gpt f) := by
  have := path_cont f hf 0; simp only [add_zero] at this; exact this

lemma bdry_dct (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (K : ℝ → R2 → ℂ)
    (hK : ContinuousOn (fun p : ℝ × R2 => K p.1 p.2) (univ ×ˢ stripPlus f h)) (bd : ℝ → ℝ)
    (hbd : Continuous bd) (hB : ∀ s, ∀ x ∈ stripPlus f h, ‖K s x‖ ≤ bd s) (a b : ℝ) :
    Tendsto (fun ε => ∫ s in a..b, K s (pt s (f s + ε))) (𝓝[>] 0)
      (𝓝 (∫ s in a..b, K s (gpt f s))) := by
  have inS : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, (pt s (f s + ε) : R2) ∈ stripPlus f h := by
    filter_upwards [ev_unif f hf h hh] with ε hε s
    exact band_sub f h ⟨by rw [pt0, pt1]; exact (hε s).1, by rw [pt1]; exact (hε s).2⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bd ?_ ?_
    (hbd.intervalIntegrable _ _) ?_
  · filter_upwards [inS] with ε hε
    exact (hK.comp_continuous (continuous_id.prodMk (path_cont f hf ε))
      (fun s => ⟨mem_univ _, hε s⟩)).aestronglyMeasurable
  · filter_upwards [inS] with ε hε
    exact Eventually.of_forall fun s _ => hB _ _ (hε s)
  · refine Eventually.of_forall fun s _ => lim_bdry f hf h hh (K s) ?_ s
    exact hK.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨mem_univ _, hx⟩)

/-- On `Γ` where `w = 0`, the tangential derivative of `w` vanishes. -/
theorem tang (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (w : R2 → ℂ)
    (Dw : R2 → (R2 →L[ℝ] ℂ)) (hb : IsBC1On (stripPlus f h) w Dw) (hw : ∀ s, w (gpt f s) = 0)
    (s : ℝ) : Dw (gpt f s) (pt 1 (deriv f s)) = 0 := by
  obtain ⟨⟨cw, cD, dw⟩, C, hC⟩ := hb
  have hd' : Continuous (deriv f) := hf.2.1
  set K : ℝ → R2 → ℂ := fun s x => Dw x (pt 1 (deriv f s))
  have vc : Continuous fun s : ℝ => (pt 1 (deriv f s) : R2) := by
    have e : (fun s : ℝ => (pt 1 (deriv f s) : R2)) = fun s => (1:ℝ) • (pt 1 0 : R2) + deriv f s • (pt 0 1 : R2) :=
      funext fun s => pt_dec _ _
    rw [e]; fun_prop
  have hK : ContinuousOn (fun p : ℝ × R2 => K p.1 p.2) (univ ×ˢ stripPlus f h) :=
    (cD.comp continuousOn_snd (fun p hp => hp.2)).clm_apply (vc.comp continuous_fst).continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (gpt_strip f hf h hh 0)).1
  have hB : ∀ s, ∀ x ∈ stripPlus f h, ‖K s x‖ ≤ C * (1 + |deriv f s|) := fun s x hx =>
    ((Dw x).le_opNorm _).trans (mul_le_mul (hC x hx).2
      ((norm_pt_le 1 _).trans (by norm_num)) (norm_nonneg _) C0)
  set φ : ℝ → ℂ := fun s => K s (gpt f s)
  have hφc : Continuous φ := hK.comp_continuous (continuous_id.prodMk (gpt_cont f hf))
    (fun s => ⟨mem_univ _, gpt_strip f hf h hh s⟩)
  have hint : ∀ s1 s2 : ℝ, ∫ s in s1..s2, φ s = 0 := by
    intro s1 s2
    have lim1 := bdry_dct f hf h hh K hK _ (continuous_const.mul (continuous_const.add hd'.abs)) hB s1 s2
    have lim2 := ((lim_bdry f hf h hh w cw s2).sub (lim_bdry f hf h hh w cw s1))
    rw [hw, hw, sub_zero] at lim2
    have eq : ∀ᶠ ε in 𝓝[>] (0:ℝ), w (pt s2 (f s2 + ε)) - w (pt s1 (f s1 + ε)) =
        ∫ s in s1..s2, K s (pt s (f s + ε)) := by
      filter_upwards [ev_unif f hf h hh] with ε hε
      have inS : ∀ s, (pt s (f s + ε) : R2) ∈ stripPlus f h := fun s =>
        band_sub f h ⟨by rw [pt0, pt1]; exact (hε s).1, by rw [pt1]; exact (hε s).2⟩
      have ic : Continuous fun s => K s (pt s (f s + ε)) :=
        hK.comp_continuous (continuous_id.prodMk (path_cont f hf ε)) (fun s => ⟨mem_univ _, inS s⟩)
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => w (pt s (f s + ε))) (fun s _ => ?_) (ic.intervalIntegrable _ _)).symm
      have hp : HasDerivAt (fun s => (pt s (f s + ε) : R2)) (pt 1 (deriv f s)) s :=
        hasDerivAt_pt (fun s => s) (fun s => f s + ε) 1 (deriv f s) s (hasDerivAt_id s)
          ((hf.1 s).hasDerivAt.add_const ε)
      exact (dw _ (mem_int f hf h s _ (hε s).1 (hε s).2)).comp_hasDerivAt s hp
    exact tendsto_nhds_unique lim1 (lim2.congr' eq)
  have hd := intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 s)
    hφc.aestronglyMeasurable.stronglyMeasurableAtFilter hφc.continuousAt
  have h0 : (fun u => ∫ t in (0:ℝ)..u, φ t) = fun _ => 0 := funext fun u => hint 0 u
  rw [h0] at hd
  exact (hd.unique (hasDerivAt_const s (0:ℂ)))


lemma side_lim (G : ℝ → ℂ) (c H h0 B : ℝ) (hcH : c < H) (hch : c < h0)
    (hG : ContinuousOn G (Ioc c H)) (hB : ∀ y ∈ Ioo c h0, ‖G y‖ ≤ B) :
    IntervalIntegrable G volume c H ∧
    Tendsto (fun ε => ∫ y in c + ε..H, G y) (𝓝[>] 0) (𝓝 (∫ y in c..H, G y)) := by
  set m := min ((c + h0) / 2) H
  have cm : c < m := lt_min (by linarith) hcH
  have mh : m < h0 := (min_le_left _ _).trans_lt (by linarith)
  have mH : m ≤ H := min_le_right _ _
  have i1 : IntervalIntegrable G volume c m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cm.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hG.mono (Ioc_subset_Ioc_right mH)).aestronglyMeasurable measurableSet_Ioc) B ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy =>
      hB y ⟨hy.1, hy.2.trans_lt mh⟩)
  have i2 : IntervalIntegrable G volume m H :=
    (hG.mono (Icc_subset_Ioc_iff mH |>.2 ⟨cm, le_rfl⟩)).intervalIntegrable_of_Icc mH
  have iT := i1.trans i2
  refine ⟨iT, ?_⟩
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∫ y in c + ε..H, G y =
      (∫ y in c..H, G y) - ∫ y in c..c + ε, G y := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < m - c := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
    have h2' : (0:ℝ) < ε := h2
    rw [intervalIntegral.integral_interval_sub_left iT
      (i1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le cm.le]; exact Icc_subset_Icc le_rfl (by linarith)))]
  refine Tendsto.congr' (EventuallyEq.symm ev) ?_
  suffices hz : Tendsto (fun ε => ∫ y in c..c + ε, G y) (𝓝[>] 0) (𝓝 0) by
    have := (tendsto_const_nhds (x := ∫ y in c..H, G y)).sub hz
    rwa [sub_zero] at this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖∫ y in c..c + ε, G y‖ ≤ B * ε := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < m - c := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
    have h2' : (0:ℝ) < ε := h2
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + ε) (C := B) (f := G)
      (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        exact hB y ⟨hy.1, by linarith [hy.2]⟩)
    rwa [show c + ε - c = ε by ring, abs_of_pos h2'] at this
  have t0 : Tendsto (fun ε : ℝ => B * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_mul_left B).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb t0


lemma open_Dplus (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : IsOpen (Dplus f) := by
  have c0 : Continuous fun x : R2 => x 0 := by fun_prop
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  exact isOpen_lt ((f_cont f hf).comp c0) c1

lemma vline_cont (b : ℝ) : Continuous fun y : ℝ => (pt b y : R2) := by
  have e : (fun y : ℝ => (pt b y : R2)) = fun y => b • (pt 1 0 : R2) + y • (pt 0 1 : R2) :=
    funext fun y => pt_dec _ _
  rw [e]; fun_prop






section dir
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w)


include hb in
lemma bnds : ∃ C, 0 ≤ C ∧ ∀ x ∈ stripPlus f h, ‖w x‖ ≤ C ∧ ‖Dw x (pt 1 0)‖ ≤ C ∧
    ‖Dw x (pt 0 1)‖ ≤ C ∧ ∀ u : R2, ‖u‖ ≤ 1 → ‖Dw x u‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb.2
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have du : ∀ u : R2, ‖u‖ ≤ 1 → ‖Dw x u‖ ≤ max C 0 := fun u hu =>
    ((Dw x).le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
      ((hC x hx).2.trans (le_max_left _ _)))
  exact ⟨(hC x hx).1.trans (le_max_left _ _), du _ (unit_e 1 0 (by norm_num)),
    du _ (unit_e 0 1 (by norm_num)), du⟩







end dir

end RLM

end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_fd (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    HasFDerivAt (fun y' => Phi k y' z)
      ((innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2))) y := by
  have h1 := (hasFDerivAt_Qpn k (y - z) (sub_ne_zero.2 hy)).comp y ((hasFDerivAt_id y).sub_const z)
  have e : ((innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2))).comp
      (ContinuousLinearMap.id ℝ R2) = (innerSL ℝ (y - z)).smulRight (2 * Qp1 k (‖y - z‖ ^ 2)) := by
    ext; simp
  rw [e] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
  exact phi_eq_Qp k hk y' z hy'

lemma qp_bound (k : ℝ) (a : ℝ) (ha : 0 < a) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a 1,
    ‖Qp k s‖ ≤ B ∧ ‖Qp1 k s‖ ≤ B := by
  have c0 : ContinuousOn (Qp k) (Icc a 1) := fun s hs =>
    (hasDerivAt_Qp k s (by linarith [hs.1])).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (Qp1 k) (Icc a 1) :=
    (Qp1_cd k).continuousOn.mono (fun s hs => show 0 < s by linarith [hs.1])
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  refine ⟨|B0| + |B1|, by positivity, fun s hs => ⟨(hB0 s hs).trans ?_, (hB1 s hs).trans ?_⟩⟩
  · linarith [le_abs_self B0, abs_nonneg B1]
  · linarith [le_abs_self B1, abs_nonneg B0]


end RLM

end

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









lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring


lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]
























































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


































end RLU

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma pt_line_cont (b : ℝ) : Continuous fun t : ℝ => (pt t b : R2) := by
  have : (fun t : ℝ => (pt t b : R2)) = fun t => t • pt 1 0 + b • pt 0 1 := funext fun t => pt_dec t b
  rw [this]; fun_prop


lemma phi_bdd (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y z : R2, d ≤ ‖y - z‖ →
    ‖Phi k y z‖ ≤ M ∧ ‖fderiv ℝ (fun y => Phi k y z) y‖ ≤ M := by
  obtain ⟨C1, hC1, hrad⟩ := radial k hk
  obtain ⟨B, hB0, hB⟩ := qp_bound k (min (d ^ 2) 1) (lt_min (by positivity) one_pos)
  refine ⟨C1 + (k + 1) * C1 + B + 2 * B, by positivity, fun y z hyz => ?_⟩
  set ρ := ‖y - z‖
  have ρ0 : 0 < ρ := by linarith
  have hne : y ≠ z := fun e => by
    have : ρ = 0 := by simp [ρ, e]
    linarith
  rw [(phi_fd k hk z y hne).fderiv, phi_eq_Qp k hk y z hne]
  have hn : ‖(innerSL ℝ (y - z)).smulRight (2 * Qp1 k (ρ ^ 2))‖ = ρ * ‖2 * Qp1 k (ρ ^ 2)‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  rw [hn]
  by_cases h1 : 1 ≤ ρ
  · obtain ⟨q1, q2⟩ := hrad ρ h1
    have r1 : ρ ^ (-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have r3 : ρ ^ (-(3/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have a1 : ‖Qp k (ρ ^ 2)‖ ≤ C1 := q1.trans (by nlinarith)
    have a2 : ρ * ‖2 * Qp1 k (ρ ^ 2)‖ ≤ (k + 1) * C1 := by
      have e : ρ * ‖2 * Qp1 k (ρ ^ 2)‖ = ‖2 * (ρ : ℂ) * Qp1 k (ρ ^ 2)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]; ring
      rw [e]
      have := norm_sub_le (2 * (ρ : ℂ) * Qp1 k (ρ ^ 2) - Complex.I * k * Qp k (ρ ^ 2)) (-(Complex.I * k * Qp k (ρ ^ 2)))
      have hI : ‖Complex.I * (k : ℂ) * Qp k (ρ ^ 2)‖ = k * ‖Qp k (ρ ^ 2)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, one_mul]
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hI] at this
      nlinarith
    constructor <;> nlinarith
  · push_neg at h1
    have hs : ρ ^ 2 ∈ Icc (min (d ^ 2) 1) 1 :=
      ⟨(min_le_left _ _).trans (pow_le_pow_left₀ hd.le hyz 2), by nlinarith⟩
    obtain ⟨b0, b1⟩ := hB _ hs
    rw [norm_mul, Complex.norm_two]
    constructor <;> nlinarith [mul_nonneg hk.le hC1]



lemma helm_sub (U : Set R2) (hU : IsOpen U) (k : ℝ) (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U)
    (hW : ContDiffOn ℝ 2 W U) (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) :
    IsHelmholtzOn U k (fun y => V y - W y) := fun y hy => by
  have e := (hV.contDiffAt (hU.mem_nhds hy)).laplacian_sub (hW.contDiffAt (hU.mem_nhds hy))
  have e' : Laplacian.laplacian (fun y => V y - W y) y = Laplacian.laplacian V y - Laplacian.laplacian W y := e
  rw [e']
  have := hVH y hy; have := hWH y hy
  linear_combination hVH y hy - hWH y hy



lemma phi_cd (k : ℝ) (hk : 0 < k) (w : R2) (U : Set R2) (hU : ∀ y ∈ U, y ≠ w) :
    ContDiffOn ℝ 2 (fun y => Phi k y w) U :=
  (RLU.phi_contDiffOn2 k hk.le w).mono fun y hy => hU y hy

lemma phi_hm (k : ℝ) (hk : 0 < k) (w : R2) (U : Set R2) (hU : ∀ y ∈ U, y ≠ w) :
    IsHelmholtzOn U k (fun y => Phi k y w) := fun y hy => phi_helmholtz k hk.le w y (hU y hy)

/-- bound for a difference of two fundamental solutions away from both sources -/
lemma diff_bdd (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y z1 z2 : R2,
    d ≤ ‖y - z1‖ → d ≤ ‖y - z2‖ →
    ‖Phi k y z1 - Phi k y z2‖ ≤ M ∧ ‖fderiv ℝ (fun y => Phi k y z1 - Phi k y z2) y‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := phi_bdd k hk d hd
  refine ⟨2 * M, by positivity, fun y z1 z2 h1 h2 => ?_⟩
  have n1 : y ≠ z1 := fun e => by rw [e, sub_self, norm_zero] at h1; linarith
  have n2 : y ≠ z2 := fun e => by rw [e, sub_self, norm_zero] at h2; linarith
  obtain ⟨a1, b1⟩ := hM y z1 h1
  obtain ⟨a2, b2⟩ := hM y z2 h2
  have hf : fderiv ℝ (fun y => Phi k y z1 - Phi k y z2) y =
      fderiv ℝ (fun y => Phi k y z1) y - fderiv ℝ (fun y => Phi k y z2) y :=
    fderiv_sub (phi_fd k hk z1 y n1).differentiableAt (phi_fd k hk z2 y n2).differentiableAt
  rw [hf]
  exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩




end RLM

end



section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_shift (k : ℝ) (y x : R2) : Phi k y x = Phi k (y - x) 0 := by unfold Phi; simp

lemma phi_fshift (k : ℝ) (y x : R2) :
    fderiv ℝ (fun y => Phi k y x) y = fderiv ℝ (fun z => Phi k z 0) (y - x) := by
  have : (fun y => Phi k y x) = fun y => (fun z => Phi k z 0) (y - x) := funext fun y => phi_shift k y x
  rw [this]; exact fderiv_comp_sub (f := fun z => Phi k z 0) x


lemma gf_cont (b : ℝ) (U : Set R2) (hU : IsOpen U) (hline : ∀ t : ℝ, (pt t b : R2) ∈ U)
    (V W : R2 → ℂ) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) :
    Continuous fun t => GF V W (pt 0 1) (pt t b) := by
  have cV : Continuous fun t => V (pt t b) := hV.continuousOn.comp_continuous (pt_line_cont b) hline
  have cW : Continuous fun t => W (pt t b) := hW.continuousOn.comp_continuous (pt_line_cont b) hline
  have cdV : Continuous fun t => fderiv ℝ V (pt t b) (pt 0 1) :=
    ((hV.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  have cdW : Continuous fun t => fderiv ℝ W (pt t b) (pt 0 1) :=
    ((hW.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous (pt_line_cont b) hline).clm_apply
      continuous_const
  exact (cV.mul cdW).sub (cW.mul cdV)




end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

theorem graph_limU (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h)
    (U : Set R2) (hU : IsOpen U) (P Q Pt Qt : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hdiv : ∀ x ∈ U, fderiv ℝ P x (pt 1 0) + fderiv ℝ Q x (pt 0 1) = 0)
    (hPt : ContinuousOn Pt (stripPlus f h)) (hQt : ContinuousOn Qt (stripPlus f h)) (B : ℝ)
    (hPB : ∀ x ∈ stripPlus f h, ‖Pt x‖ ≤ B) (hQB : ∀ x ∈ stripPlus f h, ‖Qt x‖ ≤ B)
    (hPe : ∀ s y, f s < y → y < h → P (pt s y) = Pt (pt s y))
    (hQe : ∀ s y, f s < y → y < h → Q (pt s y) = Qt (pt s y))
    (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H)
    (hUr : ∀ s y, f s < y → y ≤ H → (pt s y : R2) ∈ U) :
    (∫ y in f b..H, P (pt b y)) - (∫ y in f a..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
      ∫ s in a..b, (Qt (gpt f s) - ((deriv f s : ℝ) : ℂ) * Pt (gpt f s)) = 0 := by
  have hd' : Continuous (deriv f) := hf.2.1
  have fs : ∀ s, f s < H := fun s => (f_le_fsup f hf s).trans_lt hHf
  have fh : ∀ s, f s < h := fun s => (f_le_fsup f hf s).trans_lt hh
  -- identity for each small ε
  have evH : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < H - fsup f := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have idε : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∫ y in f b + ε..H, P (pt b y)) - (∫ y in f a + ε..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
        ∫ s in a..b, (Qt (pt s (f s + ε)) - ((deriv f s : ℝ) : ℂ) * Pt (pt s (f s + ε))) = 0 := by
    filter_upwards [evH, self_mem_nhdsWithin, ev_unif f hf h hh] with ε h1 h2 h3
    have h2' : (0:ℝ) < ε := h2
    have := graph_div (fun s => f s + ε) (deriv f) (fun s => (hf.1 s).hasDerivAt.add_const ε) hd'
      a b H hab (fun s _ => by linarith [f_le_fsup f hf s]) U hU
      (fun s _ y hy hy' => hUr s y (by linarith) hy')
      P Q hP hQ hdiv
    rw [← this]; congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [hPe s _ (h3 s).1 (h3 s).2, hQe s _ (h3 s).1 (h3 s).2]
  -- limits
  have side : ∀ c : ℝ, Tendsto (fun ε => ∫ y in f c + ε..H, P (pt c y)) (𝓝[>] 0)
      (𝓝 (∫ y in f c..H, P (pt c y))) := fun c =>
    (side_lim (fun y => P (pt c y)) (f c) H h B (fs c) (fh c)
      (hP.continuousOn.comp (vline_cont c).continuousOn (fun y hy => hUr c y hy.1 hy.2))
      (fun y hy => by rw [hPe c y hy.1 hy.2]; exact hPB _ (band_sub f h
        ⟨by rw [pt0, pt1]; exact hy.1, by rw [pt1]; exact hy.2⟩))).2
  have bot := bdry_dct f hf h hh (fun s x => Qt x - ((deriv f s : ℝ) : ℂ) * Pt x)
    ((hQt.comp continuousOn_snd (fun p hp => hp.2)).sub
      ((Complex.continuous_ofReal.comp (hd'.comp continuous_fst)).continuousOn.mul
        (hPt.comp continuousOn_snd (fun p hp => hp.2))))
    (fun s => B + |deriv f s| * B) (continuous_const.add (hd'.abs.mul continuous_const))
    (fun s x hx => by
      refine (norm_sub_le _ _).trans (add_le_add (hQB x hx) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hPB x hx) (abs_nonneg _)) a b
  have lim := (((side b).sub (side a)).add (tendsto_const_nhds (x := ∫ s in a..b, Q (pt s H)))).sub bot
  exact tendsto_nhds_unique (lim.congr' idε) tendsto_const_nhds


lemma strip_bd (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (y : R2) (hy : y ∈ stripPlus f h) :
    f (y 0) ≤ y 1 ∧ y 1 ≤ h := by
  have c0 : Continuous fun x : R2 => f (x 0) := (f_cont f hf).comp (by fun_prop)
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  refine ⟨closure_lt_subset_le c0 c1 hy.1, ?_⟩
  by_contra hc; push_neg at hc; exact hy.2 hc

section P7
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
include hf hk hh hc hb hH hw

/-- Green identity on the truncated rough domain for `w` and `G = Φ(·,x) - Φ(·,z)`,
`x` above `Γ_H`, `z` strictly below `Γ`. -/
theorem dir_greenG (x z : R2) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (hHx : H < x 1) (δ : ℝ) (hδ : 0 < δ)
    (hzf : ∀ s, z 1 + δ ≤ f s) (a b : ℝ) (hab : a ≤ b) :
    (∫ y in f b..H, GF w (fun y => Phi k y x - Phi k y z) (pt 1 0) (pt b y)) -
      (∫ y in f a..H, GF w (fun y => Phi k y x - Phi k y z) (pt 1 0) (pt a y)) +
      (∫ s in a..b, GF w (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt s H)) +
      ∫ s in a..b, (Phi k (gpt f s) x - Phi k (gpt f s) z) *
        (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) = 0 := by
  set G : R2 → ℂ := fun y => Phi k y x - Phi k y z
  have hxh : h < x 1 := by linarith
  set U : Set R2 := Dplus f ∩ {y | y 1 < x 1}
  have hUo : IsOpen U := (open_Dplus f hf).inter (isOpen_lt (by fun_prop) continuous_const)
  have Ux : ∀ y ∈ U, y ≠ x := fun y hy e => by
    have : y 1 < x 1 := hy.2; rw [e] at this; exact lt_irrefl _ this
  have Uz : ∀ y ∈ U, y ≠ z := fun y hy e => by
    have h1 : f (y 0) < y 1 := hy.1; rw [e] at h1; linarith [hzf (z 0)]
  have hGU : ContDiffOn ℝ 2 G U := (phi_cd k hk x U Ux).sub (phi_cd k hk z U Uz)
  have hGH : IsHelmholtzOn U k G := helm_sub U hUo k _ _ (phi_cd k hk x U Ux) (phi_cd k hk z U Uz)
    (phi_hm k hk x U Ux) (phi_hm k hk z U Uz)
  have hwU : ContDiffOn ℝ 2 w U := hc.mono inter_subset_left
  have hwH : IsHelmholtzOn U k w := fun y hy => hH y hy.1
  -- open set around the strip where `G` is smooth
  set O : Set R2 := {y | z 1 < y 1} ∩ {y | y 1 < x 1}
  have hOo : IsOpen O := (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have sO : stripPlus f h ⊆ O := fun y hy => by
    obtain ⟨h1, h2⟩ := strip_bd f hf h y hy
    exact ⟨by show z 1 < y 1; linarith [hzf (y 0)], by show y 1 < x 1; linarith⟩
  have Ox : ∀ y ∈ O, y ≠ x := fun y hy e => by
    have : y 1 < x 1 := hy.2; rw [e] at this; exact lt_irrefl _ this
  have Oz : ∀ y ∈ O, y ≠ z := fun y hy e => by
    have : z 1 < y 1 := hy.1; rw [e] at this; exact lt_irrefl _ this
  have hGO : ContDiffOn ℝ 2 G O := (phi_cd k hk x O Ox).sub (phi_cd k hk z O Oz)
  have cG : ContinuousOn G (stripPlus f h) := hGO.continuousOn.mono sO
  have cdG : ∀ e : R2, ContinuousOn (fun y => fderiv ℝ G y e) (stripPlus f h) := fun e =>
    ((hGO.continuousOn_fderiv_of_isOpen hOo (by norm_num)).clm_apply continuousOn_const).mono sO
  obtain ⟨⟨cw, cD, dw⟩, -⟩ := id hb
  obtain ⟨Cw, Cw0, hCw⟩ := bnds f w h Dw hb
  set d := min (x 1 - h) δ
  have d0 : 0 < d := lt_min (by linarith) hδ
  obtain ⟨M, M0, hM⟩ := diff_bdd k hk d d0
  have Gb : ∀ y ∈ stripPlus f h, ‖G y‖ ≤ M ∧ ‖fderiv ℝ G y‖ ≤ M := fun y hy => by
    obtain ⟨h1, h2⟩ := strip_bd f hf h y hy
    have c1 := coord1_le (y - x); have c2 := coord1_le (y - z)
    simp only [PiLp.sub_apply] at c1 c2
    refine hM y x z ?_ ?_
    · have := neg_le_abs (y 1 - x 1); have := min_le_left (x 1 - h) δ; linarith
    · have := le_abs_self (y 1 - z 1); have := min_le_right (x 1 - h) δ; linarith [hzf (y 0)]
  set Pt : R2 → ℂ := fun y => w y * fderiv ℝ G y (pt 1 0) - G y * Dw y (pt 1 0)
  set Qt : R2 → ℂ := fun y => w y * fderiv ℝ G y (pt 0 1) - G y * Dw y (pt 0 1)
  have e1 : ‖(pt 1 0 : R2)‖ ≤ 1 := (norm_pt_le 1 0).trans (by simp)
  have e2 : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  have tb : ∀ y ∈ stripPlus f h, ∀ e : R2, ‖e‖ ≤ 1 →
      ‖w y * fderiv ℝ G y e - G y * Dw y e‖ ≤ Cw * M + M * Cw := fun y hy e he => by
    obtain ⟨g1, g2⟩ := Gb y hy
    obtain ⟨w1, -, -, w4⟩ := hCw y hy
    have g2' : ‖fderiv ℝ G y e‖ ≤ M :=
      ((fderiv ℝ G y).le_opNorm e).trans (by nlinarith [norm_nonneg (fderiv ℝ G y)])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul w1 g2' (norm_nonneg _) Cw0) (mul_le_mul g1 (w4 e he) (norm_nonneg _) M0)
  have tc : ∀ e : R2, ContinuousOn (fun y => w y * fderiv ℝ G y e - G y * Dw y e) (stripPlus f h) :=
    fun e => (cw.mul (cdG e)).sub (cG.mul (cD.clm_apply continuousOn_const))
  have te : ∀ e : R2, ∀ s y, f s < y → y < h →
      GF w G e (pt s y) = w (pt s y) * fderiv ℝ G (pt s y) e - G (pt s y) * Dw (pt s y) e := by
    intro e s y h1 h2
    unfold GF; rw [(dw _ (mem_int f hf h s y h1 h2)).fderiv]
  have L := graph_limU f hf h hh U hUo (GF w G (pt 1 0)) (GF w G (pt 0 1)) Pt Qt
    (GF_cd hUo hwU hGU _) (GF_cd hUo hwU hGU _) (fun y hy => green_div hUo hwU hGU hwH hGH y hy)
    (tc _) (tc _) (Cw * M + M * Cw) (fun y hy => tb y hy _ e1) (fun y hy => tb y hy _ e2)
    (te _) (te _) a b H hab hHf
    (fun s y h1 h2 => ⟨show f ((pt s y : R2) 0) < (pt s y : R2) 1 by rw [pt0, pt1]; exact h1,
      show (pt s y : R2) 1 < x 1 by rw [pt1]; linarith⟩)
  have key : ∀ s, Qt (gpt f s) - ((deriv f s : ℝ) : ℂ) * Pt (gpt f s) =
      -(G (gpt f s) * (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1))) := fun s => by
    have t := tang f hf h hh w Dw hb hw s
    rw [clm_pt, Complex.ofReal_one, one_mul] at t
    simp only [Qt, Pt, hw s, zero_mul, zero_sub]
    push_cast
    linear_combination (((deriv f s : ℝ) : ℂ) * G (gpt f s)) * t
  simp only [key, intervalIntegral.integral_neg] at L
  linear_combination L

end P7

end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

/-- decay of `Φ(·,x) - Φ(·,z)` (z vertically below x) and its gradient in a horizontal band
strictly between `z` and `x` -/
lemma G_decay2 (k : ℝ) (hk : 0 < k) (x z : R2) (h0 : z 0 = x 0) (lo hi : ℝ) (hlo : z 1 < lo)
    (hhi : hi < x 1) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ y : R2, lo ≤ y 1 → y 1 ≤ hi →
      ‖Phi k y x - Phi k y z‖ ≤ CG * LPG.wt (x 0) (y 0) ∧
      ‖fderiv ℝ (fun y => Phi k y x - Phi k y z) y‖ ≤ CG * LPG.wt (x 0) (y 0) := by
  obtain ⟨R, C, hV⟩ := Phi_vertical_difference_decay k hk (|lo| + |hi| + |x 1| + |z 1|)
  set d := min (x 1 - hi) (lo - z 1)
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  obtain ⟨M, M0, hM⟩ := diff_bdd k hk d d0
  refine ⟨|C| + M * (1 + |R|) ^ (3/2:ℝ), by positivity, fun y y1 y2 => ?_⟩
  have c1 := coord1_le (y - x); have c2 := coord1_le (y - z)
  simp only [PiLp.sub_apply] at c1 c2
  have dx : d ≤ ‖y - x‖ := by
    have := neg_le_abs (y 1 - x 1); have := min_le_left (x 1 - hi) (lo - z 1); linarith
  have dz : d ≤ ‖y - z‖ := by
    have := le_abs_self (y 1 - z 1); have := min_le_right (x 1 - hi) (lo - z 1); linarith
  have nx : y ≠ x := fun e => by rw [e, sub_self, norm_zero] at dx; linarith
  have nz : y ≠ z := fun e => by rw [e, sub_self, norm_zero] at dz; linarith
  have hf : fderiv ℝ (fun y => Phi k y x - Phi k y z) y =
      fderiv ℝ (fun y => Phi k y x) y - fderiv ℝ (fun y => Phi k y z) y :=
    fderiv_sub (phi_fd k hk x y nx).differentiableAt (phi_fd k hk z y nz).differentiableAt
  have w0 : 0 ≤ LPG.wt (x 0) (y 0) := LPG.wt_nonneg _ _
  have P0 : 0 ≤ M * (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) (y 0) := by positivity
  have C0 : 0 ≤ |C| * LPG.wt (x 0) (y 0) := by positivity
  have yb : |y 1| ≤ |lo| + |hi| := abs_le.2 ⟨by linarith [neg_abs_le lo, abs_nonneg hi],
    by linarith [le_abs_self hi, abs_nonneg lo]⟩
  by_cases hR : R ≤ |y 0 - x 0|
  · have e0 : (y - x) 0 = (y - z) 0 := by simp [h0]
    have e1 : (y - x) 0 = y 0 - x 0 := by simp
    have b1 : |(y - x) 1| ≤ |lo| + |hi| + |x 1| + |z 1| := by
      simp only [PiLp.sub_apply]
      have := abs_sub (y 1) (x 1); linarith [abs_nonneg (z 1)]
    have b2 : |(y - z) 1| ≤ |lo| + |hi| + |x 1| + |z 1| := by
      simp only [PiLp.sub_apply]
      have := abs_sub (y 1) (z 1); linarith [abs_nonneg (x 1)]
    obtain ⟨a1, a2, -⟩ := hV (y - x) (y - z) e0 (by rw [e1]; exact hR) b1 b2 0 (by simp)
    have ew : (1 + |(y - x) 0|) ^ (-(3/2:ℝ)) = LPG.wt (x 0) (y 0) := by
      rw [e1, LPG.wt, abs_sub_comm]
    rw [ew] at a1 a2
    rw [hf, phi_fshift k y x, phi_fshift k y z, phi_shift k y x, phi_shift k y z]
    constructor
    · refine a1.trans ?_; nlinarith [le_abs_self C]
    · refine a2.trans ?_; nlinarith [le_abs_self C]
  · push_neg at hR
    obtain ⟨m1, m2⟩ := hM y x z dx dz
    have L : 1 ≤ (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) (y 0) := by
      have hle : 1 + |x 0 - y 0| ≤ 1 + |R| := by
        rw [abs_sub_comm]; linarith [le_abs_self R]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3/2:ℝ) ≤ 0 by norm_num)
      have q : (1 + |R|) ^ (3/2:ℝ) * (1 + |R|) ^ (-(3/2:ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      unfold LPG.wt
      calc (1:ℝ) = (1 + |R|) ^ (3/2:ℝ) * (1 + |R|) ^ (-(3/2:ℝ)) := q.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have : M ≤ M * (1 + |R|) ^ (3/2:ℝ) * LPG.wt (x 0) (y 0) := by nlinarith
    constructor <;> nlinarith

lemma wt_tend (s : ℝ) : Tendsto (fun A => LPG.wt s A) atTop (𝓝 0) ∧
    Tendsto (fun A => LPG.wt s (-A)) atTop (𝓝 0) := by
  have r := tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)
  constructor
  · have : Tendsto (fun A : ℝ => 1 + |s - A|) atTop atTop := by
      refine tendsto_atTop_add_const_left _ 1 ?_
      have : (fun A : ℝ => |s - A|) = fun A => |A - s| := funext fun A => abs_sub_comm _ _
      rw [this]; exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    exact r.comp this
  · have : Tendsto (fun A : ℝ => 1 + |s - -A|) atTop atTop := by
      refine tendsto_atTop_add_const_left _ 1 ?_
      have : (fun A : ℝ => |s - -A|) = fun A => |A + s| := funext fun A => by rw [sub_neg_eq_add, add_comm]
      rw [this]; exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    exact r.comp this

section P7
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
include hf hk hh hc hb hH hw

/-- **P7**: the Green flux of `w` and `G = Φ(·,x) - Φ(·,z)` through `Γ_H` equals minus the
boundary integral over `Γ`, assuming (B1) that `w`, `∇w` are bounded below `Γ_H`. -/
theorem dir_rep (x z : R2) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (hHx : H < x 1) (δ : ℝ)
    (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) :
    ∫ t, GF w (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t H) =
      -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) *
        (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) := by
  set G : R2 → ℂ := fun y => Phi k y x - Phi k y z
  obtain ⟨Cf, hCf⟩ := hf.2.2.1
  obtain ⟨Cd, hCd⟩ := hf.2.2.2.1
  obtain ⟨Cb, hCb⟩ := hband
  obtain ⟨CG, CG0, hG⟩ := G_decay2 k hk x z h0 (z 1 + δ / 2) H (by linarith) hHx
  have fge : ∀ s, z 1 + δ / 2 ≤ f s := fun s => by have := hzf s; linarith
  have fH : ∀ s, f s < H := fun s => (f_le_fsup f hf s).trans_lt hHf
  have e1 : ‖(pt 1 0 : R2)‖ ≤ 1 := (norm_pt_le 1 0).trans (by simp)
  have e2 : ‖(pt 0 1 : R2)‖ ≤ 1 := (norm_pt_le 0 1).trans (by simp)
  -- pointwise flux bound in `D⁺ ∩ {y₁ ≤ H}`
  have fb : ∀ y ∈ Dplus f, y 1 ≤ H → ∀ e : R2, ‖e‖ ≤ 1 →
      ‖GF w G e y‖ ≤ 2 * Cb * CG * LPG.wt (x 0) (y 0) := fun y hy hyH e he => by
    have hy1 : z 1 + δ / 2 ≤ y 1 := by have : f (y 0) < y 1 := hy; linarith [fge (y 0)]
    obtain ⟨g1, g2⟩ := hG y hy1 hyH
    obtain ⟨c1, c2⟩ := hCb y hy hyH
    have Cb0 : 0 ≤ Cb := (norm_nonneg _).trans c1
    have wt0 := LPG.wt_nonneg (x 0) (y 0)
    have g2' : ‖fderiv ℝ G y e‖ ≤ CG * LPG.wt (x 0) (y 0) :=
      ((fderiv ℝ G y).le_opNorm e).trans (by nlinarith [norm_nonneg (fderiv ℝ G y)])
    have c2' : ‖fderiv ℝ w y e‖ ≤ Cb :=
      ((fderiv ℝ w y).le_opNorm e).trans (by nlinarith [norm_nonneg (fderiv ℝ w y)])
    unfold GF
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul c1 g2' (norm_nonneg _) Cb0, mul_le_mul g1 c2' (norm_nonneg _) (by positivity)]
  -- side terms vanish
  have side : ∀ c : ℝ, ‖∫ y in f c..H, GF w G (pt 1 0) (pt c y)‖ ≤
      2 * Cb * CG * LPG.wt (x 0) c * (H - z 1) := fun c => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Cb * CG * LPG.wt (x 0) c)
      fun y hy => ?_).trans ?_
    · rw [uIoc_of_le (fH c).le] at hy
      have := fb (pt c y) (show f ((pt c y : R2) 0) < (pt c y : R2) 1 by rw [pt0, pt1]; exact hy.1)
        (by rw [pt1]; exact hy.2) _ e1
      rwa [pt0] at this
    · have : 0 ≤ 2 * Cb * CG * LPG.wt (x 0) c := by
        have := (fb (pt c H) (show f ((pt c H : R2) 0) < (pt c H : R2) 1 by rw [pt0, pt1]; exact fH c)
          (le_of_eq (pt1 c H)) _ e1)
        exact (norm_nonneg _).trans (by rwa [pt0] at this)
      refine mul_le_mul_of_nonneg_left ?_ this
      rw [abs_of_pos (by linarith [fH c])]; linarith [fge c]
  obtain ⟨wa, wb⟩ := wt_tend (x 0)
  have sideA : Tendsto (fun A : ℝ => ∫ y in f A..H, GF w G (pt 1 0) (pt A y)) atTop (𝓝 0) :=
    squeeze_zero_norm side (by simpa using (wa.const_mul (2 * Cb * CG)).mul_const (H - z 1))
  have sideB : Tendsto (fun A : ℝ => ∫ y in f (-A)..H, GF w G (pt 1 0) (pt (-A) y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun A => side (-A)) (by simpa using (wb.const_mul (2 * Cb * CG)).mul_const (H - z 1))
  -- top line
  set U : Set R2 := Dplus f ∩ {y | y 1 < x 1}
  have hUo : IsOpen U := (open_Dplus f hf).inter (isOpen_lt (by fun_prop) continuous_const)
  have Ux : ∀ y ∈ U, y ≠ x := fun y hy e => by
    have : y 1 < x 1 := hy.2; rw [e] at this; exact lt_irrefl _ this
  have Uz : ∀ y ∈ U, y ≠ z := fun y hy e => by
    have h1 : f (y 0) < y 1 := hy.1; rw [e] at h1; linarith [hzf (z 0)]
  have hGU : ContDiffOn ℝ 2 G U := (phi_cd k hk x U Ux).sub (phi_cd k hk z U Uz)
  have hlineU : ∀ t : ℝ, (pt t H : R2) ∈ U := fun t =>
    ⟨show f ((pt t H : R2) 0) < (pt t H : R2) 1 by rw [pt0, pt1]; exact fH t,
      show (pt t H : R2) 1 < x 1 by rw [pt1]; exact hHx⟩
  have IT : Integrable fun t => GF w G (pt 0 1) (pt t H) := by
    refine ((LPG.integrable_wt (x 0)).const_mul (2 * Cb * CG)).mono'
      (gf_cont H U hUo hlineU w G (hc.mono inter_subset_left) hGU).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have := fb (pt t H) (hlineU t).1 (le_of_eq (pt1 t H)) _ e2
    rwa [pt0] at this
  -- bottom
  set O : Set R2 := {y | z 1 < y 1} ∩ {y | y 1 < x 1}
  have Ox : ∀ y ∈ O, y ≠ x := fun y hy e => by
    have : y 1 < x 1 := hy.2; rw [e] at this; exact lt_irrefl _ this
  have Oz : ∀ y ∈ O, y ≠ z := fun y hy e => by
    have : z 1 < y 1 := hy.1; rw [e] at this; exact lt_irrefl _ this
  have gO : ∀ s, gpt f s ∈ O := fun s =>
    ⟨show z 1 < (pt s (f s) : R2) 1 by rw [pt1]; linarith [hzf s],
      show (pt s (f s) : R2) 1 < x 1 by rw [pt1]; linarith [fH s]⟩
  have cGg : Continuous fun s => G (gpt f s) :=
    ((phi_cd k hk x O Ox).sub (phi_cd k hk z O Oz)).continuousOn.comp_continuous (gpt_cont f hf) gO
  obtain ⟨⟨-, cD, -⟩, -⟩ := id hb
  have cDg : Continuous fun s => Dw (gpt f s) (pt 0 1) :=
    (cD.comp_continuous (gpt_cont f hf) (gpt_strip f hf h hh)).clm_apply continuous_const
  have cd' : Continuous fun s => (((1 + deriv f s ^ 2 : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add (hf.2.1.pow 2))
  obtain ⟨Cw, Cw0, hCw⟩ := bnds f w h Dw hb
  have IB : Integrable fun s => G (gpt f s) * (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) := by
    refine (((LPG.integrable_wt (x 0)).const_mul CG).mul_const ((1 + Cd ^ 2) * Cw)).mono'
      (cGg.mul (cd'.mul cDg)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    have g0 : (gpt f s) 0 = s := pt0 s (f s)
    have g1 : (gpt f s) 1 = f s := pt1 s (f s)
    obtain ⟨g, -⟩ := hG (gpt f s) (by rw [g1]; exact fge s) (by rw [g1]; exact (fH s).le)
    rw [g0] at g
    obtain ⟨-, -, d2, -⟩ := hCw _ (gpt_strip f hf h hh s)
    have dd : deriv f s ^ 2 ≤ Cd ^ 2 := by
      have := hCd s; nlinarith [abs_nonneg (deriv f s), sq_abs (deriv f s)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul g (mul_le_mul (by linarith) d2 (norm_nonneg _) (by positivity)) (by positivity)
      (mul_nonneg CG0 (LPG.wt_nonneg _ _))
  have T := intervalIntegral_tendsto_integral IT tendsto_neg_atTop_atBot tendsto_id
  have B := intervalIntegral_tendsto_integral IB tendsto_neg_atTop_atBot tendsto_id
  have lim := ((sideA.sub sideB).add T).add B
  have eq : ∀ᶠ A : ℝ in atTop, ((∫ y in f A..H, GF w G (pt 1 0) (pt A y)) -
      (∫ y in f (-A)..H, GF w G (pt 1 0) (pt (-A) y)) +
      (∫ t in -A..id A, GF w G (pt 0 1) (pt t H))) +
      (∫ s in -A..id A, G (gpt f s) * (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1))) = 0 := by
    filter_upwards [eventually_ge_atTop 0] with A hA
    exact dir_greenG f hf k hk w h hh Dw hc hb hH hw x z H hHf hhH hHx δ hδ hzf (-A) A (by linarith)
  have := tendsto_nhds_unique (lim.congr' eq) tendsto_const_nhds
  simp only [sub_zero, zero_add] at this
  linear_combination this


end P7

end RLM

end
























end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.dir_rep := @RSSD.RLM.dir_rep
