-- Prove2me | solution 1 for SeveralComplexVariables.norm_polydiscCauchyCoeffWithRadii_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:05.700049+00:00
-- url     : https://prove2.me/submissions/25733caa-dd76-495f-8f3b-317bb65012ff

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_77.hex_f8.Thm_SeveralComplexVariables_torusMap_coord_normWithRadii
public import Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) (m : Fin d → ℕ) :
    ‖polydiscCauchyCoeffWithRadii f c R m‖ ≤ M * ∏ i, (R i)⁻¹ ^ m i := by
  have hker (θ : Fin d → ℝ) : ‖cauchyKernel m c (torusMap c R θ)‖ =
      ∏ i, (R i)⁻¹ ^ (m i + 1) := by
    simp only [cauchyKernel, norm_prod, norm_pow, norm_inv,
      torusMap_coord_normWithRadii (fun i => (hR i).le)]
  rw [polydiscCauchyCoeffWithRadii, cauchyTransform, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_torusIntegral_le_of_norm_le_const
    (C := M * ∏ i, (R i)⁻¹ ^ (m i + 1)) ?_) (norm_nonneg _)).trans_eq ?_
  · intro θ
    rw [norm_smul, hker]
    exact (mul_le_mul_of_nonneg_left
      (hM _ (torusMap_mem_closedPolydiscWithRadii (fun i => (hR i).le) θ))
      (Finset.prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr (hR i).le) _)).trans_eq
        (mul_comm _ _)
  · simp only [norm_inv, norm_pow, norm_mul, norm_ofNat, norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (hR _)]
    have hp : (∏ i, R i) * (∏ i, (R i)⁻¹ ^ (m i + 1)) = ∏ i, (R i)⁻¹ ^ m i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [pow_succ]
      field_simp [(hR i).ne']
    calc
      ((2 * π) ^ d)⁻¹ * (((2 * π) ^ d * ∏ i, R i) * (M * ∏ i, (R i)⁻¹ ^ (m i + 1))) =
          M * ((∏ i, R i) * ∏ i, (R i)⁻¹ ^ (m i + 1)) := by
        field_simp
      _ = _ := by rw [hp]
end SeveralComplexVariables
