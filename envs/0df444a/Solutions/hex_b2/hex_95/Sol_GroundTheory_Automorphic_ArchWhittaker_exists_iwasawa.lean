-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:07:53.031401+00:00
-- url     : https://prove2.me/submissions/c4b2182d-3bab-4aa9-bfb1-73f568e057aa

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Theorems.hex_13.hex_64.Thm_GroundTheory_Automorphic_ArchWhittaker_GL2_ext
import Theorems.hex_82.hex_00.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_add
import Theorems.hex_eb.hex_af.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_zero
import Theorems.hex_b9.hex_1f.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_cos_sin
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
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (g : FiltrationCocycleLiftCriterion)
    (hg : 0 < (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det) :
    ∃ s x t θ : ℝ, g = zPos s * nMat x * aT t * kMat θ := by
  set A := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) with hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet : A.det = a * d - b * c := Matrix.det_fin_two A
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    rw [hdet, hc, hd] at hg; simp at hg
  set r := Real.sqrt (c ^ 2 + d ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hcd
  have hr2 : r ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hcd.le
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin (p := d / r) (r := -c / r) (by
    field_simp; rw [hr2]; ring)
  set α := A.det / r with hα
  have hα0 : 0 < α := div_pos hg hr0
  set β := (a * c + b * d) / r with hβ
  refine ⟨(Real.log α + Real.log r) / 2, β / r, (Real.log α - Real.log r) / 2, θ, ?_⟩
  have hB : g * kMat (-θ) = zPos ((Real.log α + Real.log r) / 2) * nMat (β / r) *
      aT ((Real.log α - Real.log r) / 2) := by
    apply GL2_ext
    simp only [Subgroup.coe_mul, Units.val_mul, coe_kMat, coe_zPos, coe_nMat, coe_aT, ← hA,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    have e1 : Real.exp ((Real.log α + Real.log r) / 2) * Real.exp ((Real.log α - Real.log r) / 2) = α := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_log hα0
    have e2 : Real.exp ((Real.log α + Real.log r) / 2) * Real.exp (-((Real.log α - Real.log r) / 2)) = r := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_log hr0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [e1, hα, hdet]; field_simp; ring
    · rw [mul_assoc, mul_comm (β / r), ← mul_assoc, e2, hβ]; field_simp; ring
    · field_simp; ring
    · rw [e2]; field_simp; rw [hr2]; ring
  calc g = g * kMat (-θ) * kMat θ := by rw [mul_assoc, ← kMat_add, neg_add_cancel, kMat_zero, mul_one]
    _ = _ := by rw [hB]
end GroundTheory.Automorphic.ArchWhittaker
