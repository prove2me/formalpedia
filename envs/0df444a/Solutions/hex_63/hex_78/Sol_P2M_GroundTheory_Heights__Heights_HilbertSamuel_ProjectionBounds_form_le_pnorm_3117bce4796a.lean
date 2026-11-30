-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_form_le_pnorm_3117bce4796a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:20:06.450816+00:00
-- url     : https://prove2.me/submissions/c4585a28-c718-4a17-a64b-df0c0f630c9b

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Theorems.hex_7f.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_continuous_pnorm_5304cc76d1fe
import Theorems.hex_40.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_smul_4f5670c197dc
import Theorems.hex_95.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_pos_f9fa6d6f6c61
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_f5.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eval_smul_of_isHomogeneous
import Theorems.hex_b4.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_smul_mem_pts_coord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (n : ℕ)
    (f : MvPolynomial (Ix κ) ℂ) (hf : f.IsHomogeneous n) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z ∈ pts (coordIdeal ℤ x), ‖eval z f‖ ≤ S * pnorm e z ^ n := by
  classical
  set K : Set (Ix κ → ℂ) := Metric.sphere 0 1 ∩
    {z | ∀ g ∈ coordIdeal ℤ x, eval z (map (Int.castRingHom ℂ) g) = 0} with hKdef
  have hcl : IsClosed {z : Ix κ → ℂ | ∀ g ∈ coordIdeal ℤ x,
      eval z (map (Int.castRingHom ℂ) g) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval _) continuous_const
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_right hcl
  have hKpts : K ⊆ pts (coordIdeal ℤ x) := fun z hz => ⟨fun h0 => by
    have := hz.1
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
    exact zero_ne_one this, hz.2⟩
  have hF : ContinuousOn (fun z => ‖eval z f‖ / pnorm e z ^ n) K :=
    (continuous_eval f).norm.continuousOn.div ((continuous_pnorm e).pow n).continuousOn
      fun z hz => pow_ne_zero n (pnorm_pos hfr (hKpts hz)).ne'
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF
  refine ⟨|C|, abs_nonneg _, fun z hz => ?_⟩
  have ht : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  set c : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) with hcdef
  have hcn : ‖c‖ = ‖z‖⁻¹ := by
    rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hcpos : 0 < ‖c‖ := by rw [hcn]; exact inv_pos.mpr ht
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcpos
  have hzK : c • z ∈ K := by
    refine ⟨?_, (smul_mem_pts_coord x hz hc0).2⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, hcn, inv_mul_cancel₀ ht.ne']
  have hρ := pnorm_pos hfr hz
  have h1 : ‖‖eval (c • z) f‖ / pnorm e (c • z) ^ n‖ ≤ C := hC _ hzK
  rw [ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.eval_smul_of_isHomogeneous hf, pnorm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (norm_nonneg _) hρ.le) n)),
    norm_mul, norm_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero n hcpos.ne')] at h1
  have h2 : ‖eval z f‖ ≤ C * pnorm e z ^ n := (div_le_iff₀ (pow_pos hρ n)).mp h1
  exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hρ.le n))
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
