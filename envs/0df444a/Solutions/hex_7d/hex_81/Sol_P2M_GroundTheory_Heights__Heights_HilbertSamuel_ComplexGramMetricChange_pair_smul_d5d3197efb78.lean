-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:33.606137+00:00
-- url     : https://prove2.me/submissions/3683d253-3835-41e4-880d-6ad6bfbc9658

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange
import Theorems.hex_6d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a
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
import Theorems.hex_22.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eval_smul_of_homog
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
theorem _root_.solution (m : ConeMetric ℂ (Ix κ)) {z : Ix κ → ℂ} (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    {b b' : MvPolynomial (Ix κ) ℚ} (hb : b.IsHomogeneous n) (hb' : b'.IsHomogeneous n) :
    eval (c • z) (map (algebraMap ℚ ℂ) b) * conj (eval (c • z) (map (algebraMap ℚ ℂ) b')) *
        ((Real.exp (-(n : ℝ) * (2 * Real.log (m.ρ (c • z)))) : ℝ) : ℂ) = pairVal m n b b' z := by
  have hρ : 0 < m.ρ z := m.pos z hz
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hexp : Real.exp (-(n : ℝ) * (2 * Real.log (m.ρ (c • z)))) = ((‖c‖ * m.ρ z) ^ (2 * n))⁻¹ := by
    rw [m.smul, show -(n : ℝ) * (2 * Real.log (‖c‖ * m.ρ z)) = -(((2 * n : ℕ) : ℝ) * Real.log (‖c‖ * m.ρ z)) by
      push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (mul_pos hcn hρ)]
  have hcc : c ^ n * conj c ^ n = ((‖c‖ : ℝ) : ℂ) ^ (2 * n) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    ring
  rw [hexp, eval_smul_of_homog (hb.map _), eval_smul_of_homog (hb'.map _), pairVal]
  have hρc : ((m.ρ z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hcc' : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcn.ne'
  simp only [map_mul, map_pow]
  push_cast
  field_simp
  linear_combination (eval z (map (algebraMap ℚ ℂ) b) * conj (eval z (map (algebraMap ℚ ℂ) b')) *
    ((m.ρ z : ℝ) : ℂ) ^ (2 * n)) * hcc
end GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
