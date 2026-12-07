-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_remainder_log_moment_equiv
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:47:12.108264+00:00
-- url     : https://prove2.me/submissions/607bf5d4-6059-4cd5-83ac-e4178e752235

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_28.hex_f2.Thm_Kyprianou_Ch10_Grey_branching_remainder_log_kernel
import Theorems.hex_fa.hex_a8.Thm_Kyprianou_Ch10_Grey_log_moment_outer_kernel_comparison
import Theorems.hex_d2.hex_a2.Thm_Kyprianou_Ch10_Grey_log_moment_inner_kernel_bounds

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (FiniteXLogX)

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) (hθ : 0 < θ) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) < ⊤ ↔
    FiniteXLogX T := by
  let a : ℝ := θ
  let H := fun z : Time => ∫ r in Ioc (0 : ℝ) (a*(z : ℝ)),
      (Real.exp (-r) - 1 + r) / r^2 ∂volume
  let f := fun z : Time => (z : Mass) * ENNReal.ofReal (H z)
  let g := fun z : Time => (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))
  let A := Ioi (1 : Time)
  have hA : MeasurableSet A := measurableSet_Ioi
  have hLarge : (∫⁻ z in A, (z : Mass) ∂T.jumps) < ⊤ :=
    (lintegral_mono' (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) le_rfl).trans_lt hM
  have hSmall : (∫⁻ z in Aᶜ, f z ∂T.jumps) < ⊤ := by
    let c := ENNReal.ofReal (a/2)
    calc
      _ ≤ ∫⁻ z in Aᶜ, c * min (1 : Mass) ((z : Mass)^2) ∂T.jumps := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := T.jumps) hA.compl] with z hz
        have hz' : z ≤ 1 := le_of_not_gt hz
        have hm : (z : Mass)^2 ≤ 1 := by
          rw [← ENNReal.coe_pow,← ENNReal.coe_one,ENNReal.coe_le_coe]
          exact pow_le_one₀ (by positivity) hz'
        rw [min_eq_right hm]
        have hL := (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds (a*(z : ℝ))
          (mul_nonneg θ.coe_nonneg z.coe_nonneg)).2.1
        calc
          f z ≤ (z : Mass) * ENNReal.ofReal (a*(z : ℝ)/2) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hL)
          _ = c * (z : Mass)^2 := by
            dsimp [c]
            rw [← ENNReal.ofReal_coe_nnreal (p := z),← ENNReal.ofReal_mul z.coe_nonneg,
              pow_two,← ENNReal.ofReal_mul z.coe_nonneg,← ENNReal.ofReal_mul (by positivity : 0 ≤ a/2)]
            congr 1
            ring
      _ ≤ c * (∫⁻ z, min (1 : Mass) ((z : Mass)^2) ∂T.jumps) := by
        rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.second_order_integrable
  obtain ⟨C,hC,hCmp⟩ := Kyprianou.Ch10.Grey.log_moment_outer_kernel_comparison a
    (by exact_mod_cast hθ)
  let w := fun z : Time => (z : Mass) * ENNReal.ofReal C
  have hw : Measurable w := ENNReal.continuous_coe.measurable.mul measurable_const
  have hwI : (∫⁻ z in A, w z ∂T.jumps) < ⊤ := by
    dsimp [w]
    rw [lintegral_congr (f := fun z : Time => (z : Mass) * ENNReal.ofReal C)
      (g := fun z : Time => ENNReal.ofReal C * (z : Mass)) (fun _ => mul_comm _ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLarge
  have hUp : (∫⁻ z in A, f z ∂T.jumps) ≤ (∫⁻ z in A, g z ∂T.jumps) + ∫⁻ z in A, w z ∂T.jumps := by
    rw [← lintegral_add_right _ hw]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := T.jumps) hA] with z hz
    have hzR : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z from hz)
    obtain ⟨hU,_⟩ := hCmp (z : ℝ) hzR
    dsimp [f,g,w]
    rw [← mul_add,← ENNReal.ofReal_add (Real.log_nonneg hzR.le) hC]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hU)
  have hDown : (∫⁻ z in A, g z ∂T.jumps) ≤ 2 * (∫⁻ z in A, f z ∂T.jumps) + ∫⁻ z in A, w z ∂T.jumps := by
    rw [← lintegral_const_mul' (2 : Mass) f (by simp),← lintegral_add_right _ hw]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := T.jumps) hA] with z hz
    have hzR : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z from hz)
    obtain ⟨_,hL⟩ := hCmp (z : ℝ) hzR
    have h0 : 0 ≤ H z := (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds (a*(z : ℝ))
      (mul_nonneg θ.coe_nonneg z.coe_nonneg)).1
    dsimp [f,g,w]
    rw [mul_left_comm,← mul_add,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) h0) hC]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hL)
  rw [Kyprianou.Ch10.Grey.branching_remainder_log_kernel T hk hM ρ hr θ]
  change ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) + (∫⁻ z, f z ∂T.jumps) < ⊤ ↔
    (∫⁻ z in A, g z ∂T.jumps) < ⊤
  rw [← lintegral_add_compl f hA]
  simp only [ENNReal.add_lt_top,ENNReal.ofReal_lt_top,hSmall,true_and,and_true]
  exact ⟨fun hf => hDown.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hf,hwI⟩),
    fun hg => hUp.trans_lt (ENNReal.add_lt_top.mpr ⟨hg,hwI⟩)⟩
