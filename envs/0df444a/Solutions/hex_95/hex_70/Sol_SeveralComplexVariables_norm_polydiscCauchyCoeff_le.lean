-- Prove2me | solution 1 for SeveralComplexVariables.norm_polydiscCauchyCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:37.203538+00:00
-- url     : https://prove2.me/submissions/6d54048a-3803-4cbb-99cc-813f27f8fbb7

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_4a.hex_e7.Thm_SeveralComplexVariables_torusMap_coord_norm
public import Theorems.hex_b8.hex_c2.Thm_SeveralComplexVariables_torusMap_mem_closedPolydisc
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d : ℕ} {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) (m : Fin d → ℕ) :
    ‖polydiscCauchyCoeff f c R m‖ ≤ M * R⁻¹ ^ (∑ i, m i) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c (by
    intro i _
    simp [mem_closedBall, dist_self, hR.le]))
  rw [polydiscCauchyCoeff, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_torusIntegral_le_of_norm_le_const
    (C := M * R⁻¹ ^ (∑ i, (m i + 1))) ?_)
    (norm_nonneg _)).trans_eq ?_
  · intro θ
    rw [norm_smul]
    calc
      ‖∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (m i + 1)‖ *
          ‖f (torusMap c (fun _ => R) θ)‖
          ≤ ‖∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (m i + 1)‖ * M :=
        mul_le_mul_of_nonneg_left (hM _ (torusMap_mem_closedPolydisc hR.le θ))
          (norm_nonneg _)
      _ = M * R⁻¹ ^ (∑ i, (m i + 1)) := by
        simp only [norm_prod, norm_pow, norm_inv, torusMap_coord_norm hR.le]
        rw [Finset.prod_pow_eq_pow_sum]
        ring
  · simp only [norm_inv, norm_pow, norm_mul, norm_ofNat, norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hR, abs_of_pos Real.pi_pos, Fin.prod_const]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
    simp only [one_div, pow_add]
    calc
      R ^ d * M * (R⁻¹ ^ (∑ x, m x) * R⁻¹ ^ d) =
          M * R⁻¹ ^ (∑ x, m x) * (R ^ d * R⁻¹ ^ d) := by ring
      _ = M * R⁻¹ ^ ∑ x, m x := by
        rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, mul_one]
end SeveralComplexVariables
