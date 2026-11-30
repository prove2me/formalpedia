-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:15:44.215931+00:00
-- url     : https://prove2.me/submissions/a4b1518c-2398-4b8d-9566-5819a6f99901

import Mathlib
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
import Definitions.hex_4f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartImageNull
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9c.hex_60.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiHomogIdeal_iff_9750ca4c6c9d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_70.Thm_ReciprocityTheory_AnForm_R_eval_eq_zero_of_smul
import Theorems.hex_46.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_smul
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
theorem _root_.solution {P : Ideal (MRing ι)} {y : Fin e → ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts P) (hzW : z ∈ zeroLocus ℂ W) (hzD : z ∉ ReciprocityTheory.AnForm.R.conePts R.D)
    (hΨz : Ψ (segre z) = Fin.cons 1 y) :
    ∃ x, R.pt x ∉ ReciprocityTheory.AnForm.R.conePts R.D ∧ Ψ (segre (R.pt x)) 0 ≠ 0 ∧
      resProj R Ψ x = y ∧ resW R Ψ x = segre z := by
  have hD : IsMultiHomogIdeal R.D := (GroundTheory.Heights₂.Heights.NumbersDVR.Objects.isMultiHomogIdeal_iff R.D).mp R.homog
  have hzc : z ∈ ReciprocityTheory.AnForm.R.conePts W :=
    ⟨hz.1, fun f hf => by simpa [MvPolynomial.coe_aeval_eq_eval] using hzW f hf⟩
  obtain ⟨i, x, hx, c1, hc1, h1⟩ := R.R.surj z hzc hzD
  obtain ⟨c2, hc2, h2⟩ := R.R.compat i (R.idx x) x ⟨hx, R.mem_src_idx x⟩
  set c : K → ℂ := fun k => c1 k / c2 k with hcdef
  have hc : ∀ k, c k ≠ 0 := fun k => div_ne_zero (hc1 k) (hc2 k)
  have hxc : R.pt x = fun q => c q.1 * z q := by
    funext q
    have e : c2 q.1 * R.pt x q = c1 q.1 * z q := (congrFun h2 q).symm.trans (congrFun h1 q)
    rw [hcdef, div_mul_eq_mul_div, eq_div_iff (hc2 q.1), ← e]
    ring
  have hseg : segre (R.pt x) = (∏ k, c k) • segre z := by rw [hxc, segre_smul]
  have hpc : ∏ k, c k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have hΨx : Ψ (segre (R.pt x)) = (∏ k, c k) • Fin.cons 1 y := by rw [hseg, map_smul, hΨz]
  have h0 : Ψ (segre (R.pt x)) 0 = ∏ k, c k := by simp [hΨx]
  refine ⟨x, fun h => hzD ?_, by rw [h0]; exact hpc, ?_, ?_⟩
  · have hz' : z = fun q => (c q.1)⁻¹ * R.pt x q := by
      funext q
      rw [hxc, ← mul_assoc, inv_mul_cancel₀ (hc q.1), one_mul]
    refine ⟨hz.1, ?_⟩
    rw [hz']
    exact ReciprocityTheory.AnForm.R.eval_eq_zero_of_smul hD (fun k => (c k)⁻¹) (R.pt x) h.2
  · funext i
    simp only [resProj, hΨx, h0, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
    field_simp
  · rw [resW, h0, hseg, smul_smul, inv_mul_cancel₀ hpc, one_smul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
