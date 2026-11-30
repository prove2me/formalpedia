-- Prove2me | solution 1 for SeveralComplexVariables.hasSum_polydiscTaylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:49.787778+00:00
-- url     : https://prove2.me/submissions/3f263c7a-a319-4981-8524-674010d76fd3

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_77.hex_88.Thm_SeveralComplexVariables_hasSum_multiIndex_cauchyKernel
public import Theorems.hex_3d.hex_18.Thm_SeveralComplexVariables_torusIntegrable_cauchyKernel_multi
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
public import Theorems.hex_63.hex_a0.Thm_SeveralComplexVariables_hasSum_torusIntegral_of_uniform
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_18.hex_66.Thm_SeveralComplexVariables_polydisc_cauchyWithRadii
public import Theorems.hex_77.hex_f8.Thm_SeveralComplexVariables_torusMap_coord_normWithRadii
public import Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.count_multiIndexList
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


section
@[expose] public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
namespace SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E] in
private theorem norm_cauchyTaylor_integrand_le {f : (Fin d → ℂ) → E}
    {c h : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (m : Fin d → ℕ) (θ : Fin d → ℝ) :
    ‖(∏ i, h i ^ m i) • cauchyKernel m c (torusMap c R θ) • f (torusMap c R θ)‖ ≤
      (M * ∏ i, (R i)⁻¹) * ∏ i, (‖h i‖ / R i) ^ m i := by
  calc
    _ = (∏ i, ‖h i‖ ^ m i) * (∏ i, (R i)⁻¹ ^ (m i + 1)) * ‖f (torusMap c R θ)‖ := by
      simp only [norm_smul, cauchyKernel, norm_prod, norm_pow, norm_inv,
        torusMap_coord_normWithRadii (fun i => (hR i).le), mul_assoc]
    _ ≤ (∏ i, ‖h i‖ ^ m i) * (∏ i, (R i)⁻¹ ^ (m i + 1)) * M :=
      mul_le_mul_of_nonneg_left
        (hM _ (torusMap_mem_closedPolydiscWithRadii (fun i => (hR i).le) θ))
        (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
          (Finset.prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr (hR i).le) _))
    _ = _ := by
      simp only [div_eq_mul_inv, mul_pow, pow_succ, Finset.prod_mul_distrib]
      ring
end SeveralComplexVariables
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i) (hh : ∀ i, ‖h i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSum (fun m : Fin d → ℕ => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (f (c + h)) := by
  let T (m : Fin d → ℕ) (z : Fin d → ℂ) := (∏ i, h i ^ m i) • cauchyKernel m c z • f z
  let a (m : Fin d → ℕ) := (M * ∏ i, (R i)⁻¹) * ∏ i, (‖h i‖ / R i) ^ m i
  have hq : ∀ i, ‖‖h i‖ / R i‖ < 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hR i).le), div_lt_one (hR i)]
    exact hh i
  have ha : Summable a := (hasSum_pi_geometric (fun i => ‖h i‖ / R i) hq).summable.mul_left _
  have hc : c ∈ polydiscWithRadii c R := mem_polydiscWithRadii.mpr (by simpa using hR)
  have hTi (m : Fin d → ℕ) : TorusIntegrable (T m) c R :=
    (torusIntegrable_cauchyKernel_multi hR hc hfc m).smul (∏ i, h i ^ m i)
  have hs := hasSum_torusIntegral_of_uniform (g := fun z => (∏ i, (z i - (c + h) i)⁻¹) • f z)
    ha hTi (fun m θ => norm_cauchyTaylor_integrand_le hR hM m θ) (fun θ => by
      have hz : ∀ i, torusMap c R θ i ≠ c i := by
        intro i hi
        have H := torusMap_coord_normWithRadii (c := c) (fun i => (hR i).le) θ i
        rw [hi, sub_self, norm_zero] at H
        exact (hR i).ne' H.symm
      have H := hasSum_multiIndex_cauchyKernel (h := h) hz (fun i => by
        rw [torusMap_coord_normWithRadii (fun i => (hR i).le)]; exact hh i)
      simpa only [T, smul_smul, smul_eq_mul] using H.smul_const (f (torusMap c R θ)))
  have hn := hs.const_smul (((2 * π * I : ℂ) ^ d)⁻¹)
  have hterm (m : Fin d → ℕ) : (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m =
      (((2 * π * I : ℂ) ^ d)⁻¹) • torusIntegral (T m) c R := by
    dsimp only [polydiscCauchyCoeffWithRadii, cauchyTransform, T]
    rw [torusIntegral_smul]
    exact smul_comm _ _ _
  rw [polydisc_cauchyWithRadii hR (fun i => by simpa using hh i) hfc hfa] at hn
  simpa only [hterm] using hn
end SeveralComplexVariables
