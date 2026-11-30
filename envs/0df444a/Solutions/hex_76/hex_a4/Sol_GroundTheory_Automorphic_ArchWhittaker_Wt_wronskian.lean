-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.Wt_wronskian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:16:12.449324+00:00
-- url     : https://prove2.me/submissions/a79eca57-ef14-4d6d-9274-6f6116c1cd66

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_ab.hex_67.Thm_GroundTheory_Automorphic_ArchWhittaker_q_bounds
import Theorems.hex_5b.hex_2b.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_Wt_bound_y
import Theorems.hex_b4.hex_af.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y__20ba73528fae
import Theorems.hex_57.hex_5a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_be.hex_58.Thm_GroundTheory_Automorphic_ArchWhittaker_wronskian_eq_zero_of_moderate
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {l m : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) (hm : hGL2.IsSmoothContinuous (πσ σ) m)
    {ψ : ℝ → ℂ} {θ : ℝ} (hθ : θ ≠ 0) (hψ : HasDerivAt ψ (I * θ) 0)
    (hWl : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    (hWm : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ m (σ (nMat x) w) = ψ x * lT σ m w)
    {k : ℤ} {v : H} (hv : IsSm σ v) (hk : v ∈ weightSpace σ k) {α : ℂ}
    (hα : Lop σ (Rop σ v) = α • v) :
    Wt σ l v 0 * Wt σ m (dπ σ lH v) 0 - Wt σ l (dπ σ lH v) 0 * Wt σ m v 0 = 0 := by
  obtain ⟨Y₀, hY₀, hre, hnorm⟩ := q_bounds hθ (-(θ * k) : ℂ) ((k * (k + 2) + α) / 4)
  obtain ⟨Cl, Nl, hCl⟩ := exists_Wt_bound_y hl hv
  obtain ⟨Cm, Nm, hCm⟩ := exists_Wt_bound_y hm hv
  have hY : 0 < max Y₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key := ArchWhittaker.wronskian_eq_zero_of_moderate (Y₀ := max Y₀ 1)
    (q := fun y : ℝ => (((θ ^ 2 : ℝ) : ℂ) + (-(θ * k) : ℂ) / y + ((k * (k + 2) + α) / 4) / y ^ 2))
    hY (c := |θ| / 2) (by positivity)
    (fun y hy => hre y (le_trans (le_max_left _ _) hy))
    (fun y hy => hnorm y (le_trans (le_max_left _ _) hy))
    (fun y hy => hasDerivAt_Wt_y hl hψ hWl hv hy)
    (fun y hy => hasDerivAt_Wt_y' hl hψ hWl hv hk hα hy)
    (fun y hy => hasDerivAt_Wt_y hm hψ hWm hv hy)
    (fun y hy => hasDerivAt_Wt_y' hm hψ hWm hv hk hα hy)
    ⟨Cl, Nl, fun y hy => hCl y (le_trans (le_max_right _ _) hy)⟩
    ⟨Cm, Nm, fun y hy => hCm y (le_trans (le_max_right _ _) hy)⟩
  simp only [Real.log_one, zero_div, Complex.ofReal_one, mul_one] at key
  linear_combination 2 * key
end GroundTheory.Automorphic.ArchWhittaker
