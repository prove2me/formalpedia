-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.q_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:02.915135+00:00
-- url     : https://prove2.me/submissions/130a99ca-1e3e-44a0-b97f-7d9ad75cc02a

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {θ : ℝ} (hθ : θ ≠ 0) (A B : ℂ) : ∃ Y₀ > (0 : ℝ),
    (∀ y ≥ Y₀, (|θ| / 2) ^ 2 ≤ ((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ).re) ∧
    (∀ y ≥ Y₀, ‖((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ)‖ ≤ θ ^ 2 + ‖A‖ + ‖B‖) := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  refine ⟨max 1 (2 * (‖A‖ + ‖B‖) / θ ^ 2), lt_of_lt_of_le one_pos (le_max_left _ _), ?_, ?_⟩
  · intro y hy
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
    have hy2 : 2 * (‖A‖ + ‖B‖) / θ ^ 2 ≤ y := le_trans (le_max_right _ _) hy
    have hA : |(A / y).re| ≤ ‖A‖ / y := by
      calc |(A / y).re| ≤ ‖A / y‖ := Complex.abs_re_le_norm _
        _ = ‖A‖ / y := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    have hB : |(B / y ^ 2).re| ≤ ‖B‖ / y := by
      calc |(B / y ^ 2).re| ≤ ‖B / (y : ℂ) ^ 2‖ := by
            rw [show (B / (y : ℂ) ^ 2) = B / ((y ^ 2 : ℝ) : ℂ) by push_cast; ring]
            exact Complex.abs_re_le_norm _
        _ = ‖B‖ / y ^ 2 := by rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le]
        _ ≤ ‖B‖ / y := by
            apply div_le_div_of_nonneg_left (norm_nonneg _) hy0
            nlinarith
    have hre : ((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ).re = θ ^ 2 + (A / y).re + (B / y ^ 2).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
    rw [hre]
    have hsum : (‖A‖ + ‖B‖) / y ≤ θ ^ 2 / 2 := by
      rw [div_le_iff₀ hy0]
      rw [div_le_iff₀ hθ2] at hy2
      nlinarith
    have : (‖A‖ / y) + (‖B‖ / y) = (‖A‖ + ‖B‖) / y := by ring
    have hab : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    nlinarith [abs_le.1 hA, abs_le.1 hB]
  · intro y hy
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
    calc ‖((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ)‖ ≤ ‖((θ ^ 2 : ℝ) : ℂ)‖ + ‖A / y‖ + ‖B / (y : ℂ) ^ 2‖ :=
          norm_add₃_le
      _ ≤ θ ^ 2 + ‖A‖ + ‖B‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hθ2.le, norm_div, norm_div, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hy0.le]
          gcongr
          · exact div_le_self (norm_nonneg _) hy1
          · exact div_le_self (norm_nonneg _) (one_le_pow₀ hy1)
end GroundTheory.Automorphic.ArchWhittaker
