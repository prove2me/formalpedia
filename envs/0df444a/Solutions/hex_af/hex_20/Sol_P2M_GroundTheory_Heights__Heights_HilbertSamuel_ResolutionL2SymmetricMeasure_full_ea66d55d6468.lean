-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_full_ea66d55d6468
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:38.125324+00:00
-- url     : https://prove2.me/submissions/0828bc19-6cdd-425f-8d53-a1a89b0782dc

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Theorems.hex_6b.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_mem_coordIdeal_of_isHomogeneous__dd8b35ea85db
import Theorems.hex_65.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_continuous_conjPt__12db1551c9a5
import Theorems.hex_e3.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_ptNorm_b9cb7cdc22d3
import Theorems.hex_37.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_conjPt_05b5106ba667
import Theorems.hex_f1.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_eq_of_sub_mem_0c18c31e1cd1
import Theorems.hex_77.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_resPt_mem_16bd03999d28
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
theorem _root_.solution : ResolutionL2SymmetricMeasure.Statement := by
  intro D Ω _ _ κ _ d hmeas n f hf
  classical
  have hex : ∃ g : MvPolynomial (Ix κ) ℤ, g.IsHomogeneous n ∧ aeval d.x g = aeval d.x f := ⟨f, hf, rfl⟩
  unfold IndefiniteRowSideFullHecke.HilbertSamuel.secNorm
  rw [dif_pos hex]
  obtain ⟨hgh, hgx⟩ := hex.choose_spec
  generalize hex.choose = g at hgh hgx ⊢

  have hfg : f - g ∈ coordIdeal ℤ d.x :=
    mem_coordIdeal_of_isHomogeneous' d.x (hf.sub hgh) (by rw [map_sub, hgx, sub_self])
  unfold resolutionSectionL2Norm l2Norm
  set σ := Int.castRingHom ℂ
  have e1 : ∀ y, ptNorm d.m σ n f (resPt d y) = ptNorm d.m σ n g (resPt d y) := fun y =>
    ptNorm_eq_of_sub_mem hfg d.m n (resPt_mem d y)
  have e2 : ∀ y, ptNorm d.m σ n f (conjPt (resPt d y)) = ptNorm d.m σ n g (resPt d y) := fun y => by
    rw [ptNorm_conjPt d.conjInv, e1]
  congr 1
  simp_rw [e1, e2]
  have hψ : Measurable fun z => ptNorm d.m σ n g z ^ 2 := (measurable_ptNorm d.m d.smooth n g).pow_const 2
  have hA : AEMeasurable (resPt d) d.dV := hmeas.aemeasurable
  have hB : AEMeasurable (conjPt ∘ resPt d) d.dV := (continuous_conjPt'.measurable.comp hmeas).aemeasurable
  have hBψ : ∀ y, ptNorm d.m σ n g ((conjPt ∘ resPt d) y) ^ 2 = ptNorm d.m σ n g (resPt d y) ^ 2 := fun y => by
    rw [Function.comp_apply, ptNorm_conjPt d.conjInv]
  have iA : Integrable (fun z => ptNorm d.m σ n g z ^ 2) (d.dV.map (resPt d)) ↔
      Integrable (fun y => ptNorm d.m σ n g (resPt d y) ^ 2) d.dV :=
    integrable_map_measure hψ.aestronglyMeasurable hA
  have iB : Integrable (fun z => ptNorm d.m σ n g z ^ 2) (d.dV.map (conjPt ∘ resPt d)) ↔
      Integrable (fun y => ptNorm d.m σ n g (resPt d y) ^ 2) d.dV := by
    rw [integrable_map_measure hψ.aestronglyMeasurable hB]
    exact integrable_congr (Filter.Eventually.of_forall hBψ)
  have jA : ∫ z, ptNorm d.m σ n g z ^ 2 ∂(d.dV.map (resPt d)) =
      ∫ y, ptNorm d.m σ n g (resPt d y) ^ 2 ∂d.dV :=
    integral_map hA hψ.aestronglyMeasurable
  have jB : ∫ z, ptNorm d.m σ n g z ^ 2 ∂(d.dV.map (conjPt ∘ resPt d)) =
      ∫ y, ptNorm d.m σ n g (resPt d y) ^ 2 ∂d.dV := by
    rw [integral_map hB hψ.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hBψ)
  unfold IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure
  rw [integral_smul_measure]
  by_cases hi : Integrable (fun y => ptNorm d.m σ n g (resPt d y) ^ 2) d.dV
  · rw [integral_add_measure (iA.2 hi) (iB.2 hi), jA, jB]
    simp
  · have hn : ¬ Integrable (fun z => ptNorm d.m σ n g z ^ 2) (d.dV.map (resPt d) + d.dV.map (conjPt ∘ resPt d)) := by
      rw [integrable_add_measure]
      exact fun h => hi (iA.1 h.1)
    rw [integral_undef hn, integral_undef hi]
    simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
