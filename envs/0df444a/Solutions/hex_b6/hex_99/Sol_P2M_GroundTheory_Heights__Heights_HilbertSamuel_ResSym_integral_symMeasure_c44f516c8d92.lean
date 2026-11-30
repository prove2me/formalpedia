-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:21.493367+00:00
-- url     : https://prove2.me/submissions/80f4c1f5-a5b8-4d59-81b4-c57615c582b9

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Theorems.hex_42.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_degZero_normPt_c97795a86b20
import Theorems.hex_b5.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_smul_9c6b139c94ba
import Theorems.hex_c4.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
import Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution (d : HSMDatum D Ω κ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : (Ix κ → ℂ) → E} (hgc : ContinuousOn g {0}ᶜ) (hg : ∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) :
    ∫ z, g z ∂(symMeasure d) =
      (2⁻¹ : ℝ) • ((∫ y, g (resPt d y) ∂d.dV) + ∫ y, g (conjPt (resPt d y)) ∂d.dV) := by
  have := d.vol.1
  have hm := measurable_symPt d
  have hc : Measurable (conjPt ∘ symPt d) := continuous_conjPt.measurable.comp hm
  have hgm : Measurable g := measurable_of_continuousOn_compl_singleton 0 hgc
  have e1 : (fun y => g (symPt d y)) = fun y => g (resPt d y) := by
    funext y
    exact degZero_normPt hg _
  have hgconj : ∀ (c : ℂ) z, c ≠ 0 → g (conjPt (c • z)) = g (conjPt z) := fun c z hc' => by
    rw [conjPt_smul, hg _ _ ((map_ne_zero _).2 hc')]
  have e2 : (fun y => g ((conjPt ∘ symPt d) y)) = fun y => g (conjPt (resPt d y)) := by
    funext y
    exact degZero_normPt (g := fun z => g (conjPt z)) hgconj _
  have hc1 := continuous_degZero_resPt d hgc hg
  have hc2 := continuous_degZero_conj_resPt d hgc hg
  have hi1 : Integrable (fun y => g (resPt d y)) d.dV :=
    integrableOn_univ.1 (hc1.continuousOn.integrableOn_compact isCompact_univ)
  have hi2 : Integrable (fun y => g (conjPt (resPt d y))) d.dV :=
    integrableOn_univ.1 (hc2.continuousOn.integrableOn_compact isCompact_univ)
  have hI1 : Integrable g (d.dV.map (symPt d)) := by
    rw [integrable_map_measure hgm.aestronglyMeasurable hm.aemeasurable]
    change Integrable (fun y => g (symPt d y)) d.dV
    rw [e1]; exact hi1
  have hI2 : Integrable g (d.dV.map (conjPt ∘ symPt d)) := by
    rw [integrable_map_measure hgm.aestronglyMeasurable hc.aemeasurable]
    change Integrable (fun y => g ((conjPt ∘ symPt d) y)) d.dV
    rw [e2]; exact hi2
  rw [symMeasure, integral_smul_measure, integral_add_measure hI1 hI2,
    integral_map hm.aemeasurable hgm.aestronglyMeasurable,
    integral_map hc.aemeasurable hgm.aestronglyMeasurable]
  simp only [e1]
  rw [e2, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
