-- Prove2me | solution 1 for UnitaryProducts.Paper.frameBound_le_zero_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:36.895575+00:00
-- url     : https://prove2.me/submissions/ba44c23e-7646-42de-bf6a-a257ff32e382

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_1f.hex_d3.Thm_UnitaryProducts_Paper_frameMult_eq_partialFractions
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open Real Set Complex UnitaryProducts.Corrector UnitaryProducts Filter
noncomputable section
namespace UnitaryProducts.Paper
private theorem one_le_pnat_sq (n : ℕ+) : (1:ℝ) ≤ (n:ℝ)^2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr n.pos)
private theorem pf_den {n : ℕ+} {y : ℝ} (hy : y ^ 2 < 4 * π ^ 2) :
    0 < (4 * π^2-y ^ 2)*(n:ℝ)^2 ∧ (4 * π^2-y ^ 2)*(n:ℝ)^2 ≤ 4 * π^2*(n:ℝ)^2-y ^ 2 :=
  ⟨mul_pos (sub_pos.mpr hy) (zero_lt_one.trans_le (one_le_pnat_sq n)),
    by linarith [mul_le_mul_of_nonneg_left (one_le_pnat_sq n) (sq_nonneg y)]⟩
private theorem pf_le {n : ℕ+} {y : ℝ} (hy : y ^ 2 < 4 * π ^ 2) :
    2/(4 * π^2*(n:ℝ)^2-y ^ 2) ≤ 2/(4 * π^2-y ^ 2)*(1/(n:ℝ)^2) := by
  rw [div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left zero_le_two (pf_den hy).1 (pf_den hy).2
private theorem summable_pnat_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ 1/(n:ℝ)^p) :=
  (Real.summable_one_div_nat_pow.mpr hp).comp_injective PNat.coe_injective
private theorem tsum_pnat_inv_sq : ∑' n : ℕ+, 1/(n:ℝ)^2 = π^2/6 := by
  have hz := (tsum_zero_pnat_eq_tsum_nat hasSum_zeta_two.summable).trans hasSum_zeta_two.tsum_eq
  simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero, zero_add] using hz
private theorem frameBound_eq_pf {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    frameBound w = ∑' n : ℕ+, 2/(4 * π^2*(n:ℝ)^2-w ^ 2) := by
  rw [← frameMult_eq_partialFractions (ne_two_pi_mul_of_abs_lt ((abs_of_nonneg hw0).trans_lt hw)),
    ← frameBound_abs_eq_frameMult ((abs_of_nonneg hw0).trans_lt hw), abs_of_nonneg hw0]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex UnitaryProducts.Corrector UnitaryProducts Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    frameBound w ≤ (π^2/3)/(4 * π^2-w ^ 2) := by
  have hy : w ^ 2 < 4 * π^2 := (sq_lt_sq' (by linarith [pi_pos]) hw).trans_eq (by ring)
  have hs : Summable (fun n : ℕ+ ↦ 2/(4 * π^2*(n:ℝ)^2-w ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (div_pos two_pos ((pf_den hy).1.trans_le (pf_den hy).2)).le)
      (fun _ ↦ pf_le hy) ((summable_pnat_pow one_lt_two).mul_left _)
  rw [frameBound_eq_pf hw0 hw]
  refine (hs.tsum_le_tsum (fun _ ↦ pf_le hy)
    ((summable_pnat_pow one_lt_two).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_pnat_inv_sq]; ring
end UnitaryProducts.Paper
