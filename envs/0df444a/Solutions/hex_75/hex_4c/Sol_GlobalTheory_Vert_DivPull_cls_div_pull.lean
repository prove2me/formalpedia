-- Prove2me | solution 1 for GlobalTheory.Vert.DivPull.cls_div_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:46.880025+00:00
-- url     : https://prove2.me/submissions/dc6385d0-dfc8-44eb-b7a7-8b26248ea5d2

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Theorems.hex_84.hex_4d.Thm_GlobalTheory_Vert_DivPull_val_detUnit_pull
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_Vert_Model_GenIso_genEquiv_eqn_div
import Theorems.hex_a4.hex_ee.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq
import Theorems.hex_32.hex_35.Thm_GlobalTheory_Vert_VertDiv_IsIsom_cls_eq
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_Vert_VertDiv_IsSum_cls_eq
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res
  pullback_map_app_pullbackSections)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.DivPull
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z Z₁ : Model O}
  {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str) {E E' : Z.X.Modules} {r : ℕ}
namespace GlobalTheory.Vert.DivPull
theorem _root_.solution (hE : IsVB E r) (hE' : IsVB E' r) (φ : Z.GenIso E E') :
    ((φ.pull hf).div (hE.pullback f) (hE'.pullback f)).cls = vPull hf (φ.div hE hE').cls := by
  have := hE.isQuasicoherent
  have := hE'.isQuasicoherent
  have := (hE.pullback f).isQuasicoherent
  have := (hE'.pullback f).isQuasicoherent
  have := (hE.pullback Z.gen.ι).isQuasicoherent
  rw [← VertDiv.cls_pull, ← add_zero ((φ.div hE hE').pull hf).cls, ← VertDiv.cls_zero Z₁]
  refine VertDiv.IsSum.cls_eq fun i j k => ?_
  let p : ((φ.pull hf).div (hE.pullback f) (hE'.pullback f)).M.ι :=
    (pullChart (i ⟨⟩).1 f, pullChart (i ⟨⟩).2 f)
  have hp : ((φ.div hE hE').pull hf).M.U i ≤
      ((φ.pull hf).div (hE.pullback f) (hE'.pullback f)).M.U p := LB.pull_U_le f i
  have key {W : Z₁.X.Opens} (hW : W ≤ Z₁.gen ⊓ ((φ.div hE hE').pull hf).M.U i) :
      ((φ.pull hf).div (hE.pullback f) (hE'.pullback f)).eqn p (hW.trans (inf_le_inf_left _ hp)) =
        ((φ.div hE hE').pull hf).eqn i hW := by
    have hW' : W ≤ f ⁻¹ᵁ (Z.gen ⊓ ((i ⟨⟩).1.U ⊓ (i ⟨⟩).2.U)) :=
      hW.trans (inf_le_inf (preimage_gen hf).ge hp)
    have e : ((φ.div hE hE').pull hf).eqn i hW =
        (f.appLE _ _ hW').hom ((φ.div hE hE').eqn (i ⟨⟩) le_rfl) := by
      change resG Z₁.X _ (resG Z₁.X _ ((f.appLE _ _ (LB.pull_inf_le f _ i)).hom _)) = _
      rw [LB.resG_appLE, LB.resG_appLE, VertDiv.eqn]
      exact (LB.appLE_resG _ _ _ _).symm
    have w : GenIso.genMap hf ≫ Z.gen.ι = Z₁.gen.ι ≫ f := f.resLE_comp_ι (preimage_gen hf).ge
    have hT : Z₁.gen.ι ⁻¹ᵁ W ≤ GenIso.genMap hf ⁻¹ᵁ Z.gen.ι ⁻¹ᵁ
        (Z.gen ⊓ ((i ⟨⟩).1.U ⊓ (i ⟨⟩).2.U)) := by
      rw [← Scheme.Hom.comp_preimage, w]
      exact Z₁.gen.ι.preimage_mono hW'
    refine (genEquiv (hW.trans inf_le_left)).injective ?_
    refine (GenIso.genEquiv_eqn_div _ _ _ _ _ _).trans ?_
    rw [val_detUnit_pull hf φ _ _ (Z.gen.ι.preimage_mono inf_le_right) _ hT, e,
      ← GenIso.genEquiv_eqn_div φ hE hE' _ _ le_rfl, genEquiv_apply, genEquiv_apply]
    have e₁ := Scheme.Hom.comp_appLE (GenIso.genMap hf) Z.gen.ι
      (Z.gen ⊓ ((i ⟨⟩).1.U ⊓ (i ⟨⟩).2.U)) _ hT
    have e₂ := Scheme.Hom.appLE_comp_appLE Z₁.gen.ι f _ _ _ hW' le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at e₂
    have e₃ : ∀ {j j' : Z₁.gen.toScheme ⟶ Z.X} (_ : j = j') (U V h h'),
      j.appLE U V h = j'.appLE U V h' := by rintro _ _ rfl _ _ _ _; rfl
    exact congr(($(e₁.symm.trans ((e₃ w _ _ _ _).trans e₂.symm))).hom _)
  refine ⟨res (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans hp)))
    (((φ.pull hf).div (hE.pullback f) (hE'.pullback f)).M.g k p), ?_⟩
  rw [← key, LB.val_res, LB.resG_resG]
  refine (VertDiv.eqn_rel _ k p _ (inf_le_inf_left _ (inf_le_left.trans (inf_le_left.trans hp)))
    _).trans (congrArg _ ?_)
  exact (mul_one _).symm.trans (congrArg _ (map_one _).symm)
end GlobalTheory.Vert.DivPull
