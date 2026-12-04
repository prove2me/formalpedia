-- Prove2me | solution 1 for GlobalTheory.ArcLieCompare.isTangent_of_isLieImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:01.273096+00:00
-- url     : https://prove2.me/submissions/877749d8-8d43-42ad-a8ab-8ae7f7319a7c

import Mathlib
import Definitions.hex_93.hex_bd.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieArcSt
import Definitions.hex_cd.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LieLiftsTangentReduction
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Theorems.hex_e4.hex_de.Thm_P2M_GlobalTheory_ArcLieCompare_prod_O__zero_0f37bfd4b48d
import Theorems.hex_ca.hex_ea.Thm_GlobalTheory_ArcLieCompare_eSec_fstG
import Theorems.hex_d1.hex_17.Thm_GlobalTheory_ArcLieCompare_eq_eSec
import Theorems.hex_00.hex_3f.Thm_GlobalTheory_ArcLieCompare_val_eq_one_of_genRelR
import Theorems.hex_0a.hex_77.Thm_GlobalTheory_ArcLieCompare_epsRed_dualMapR
import Theorems.hex_a4.hex_78.Thm_GlobalTheory_ArcLieCompare_spMap_comp
import Theorems.hex_cf.hex_74.Thm_GlobalTheory_ArcLieCompare_epsRed_hom
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_ConstTan_dualMapR_eps
import Theorems.hex_81.hex_22.Thm_GlobalTheory_ConstTan_dualMapR_inl
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLieCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LieLiftsTangentReduction
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {K₁ : Type} [Field K₁] {b : O →+* K₁}
  {a : ArcIn Dw l β K₁ b} {χ : Sp (PowerSeries K₁) ⟶ Y.X}
namespace GlobalTheory.ArcLieCompare
theorem _root_.solution
    (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := K₁)) PowerSeries.X χ)
    {ν : GtPt a.D₀ (epsR K₁)} (hν : IsGtTangent ν) {v : epsR (PowerSeries K₁) ⟶ W.t.G} (hv : IsLieImage W ν v) :
    IsTangent v := by
  let I : Ideal (PowerSeries K₁) := Ideal.span {PowerSeries.X}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact PowerSeries.X_prime.not_isUnit
  have : IsAdicComplete I (PowerSeries K₁) := inferInstance
  refine hom_ext_of_isHausdorff I fun e => ?_
  have : IsLocalRing (PowerSeries K₁ ⧸ I ^ (e + 1)) := isLocalRing_quotient_pow hI e
  have := ConstTan.isLocalRing_dual (PowerSeries K₁ ⧸ I ^ (e + 1))
  let m : PowerSeries K₁ →+* PowerSeries K₁ ⧸ I ^ (e + 1) := Ideal.Quotient.mk _
  let κ := dualMapR (m.comp (PowerSeries.C (R := K₁)))
  let s := (epsR (PowerSeries K₁ ⧸ I ^ (e + 1))).hom
  let r := epsRed (PowerSeries K₁ ⧸ I ^ (e + 1))
  have hs : s ≫ thick (PowerSeries K₁) I e = spMap (dualMapR m) ≫ (epsR (PowerSeries K₁)).hom := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext fun r => (ConstTan.dualMapR_inl m r).symm)
  let xe : Sp (DualNumber (PowerSeries K₁ ⧸ I ^ (e + 1))) ⟶ (thickObj (PowerSeries K₁) I e W.t.G).left :=
    pullback.lift (spMap (dualMapR m) ≫ v.left) s (by rw [Category.assoc, Over.w v, hs])
  have hx : xe ≫ (fstG I e W.t.G).left = spMap (dualMapR m) ≫ v.left := pullback.lift_fst _ _ _
  have hx' : xe ≫ (thickObj (PowerSeries K₁) I e W.t.G).hom = s := pullback.lift_snd _ _ _
  have h' := hv e (dualMapR m) κ xe (ConstTan.dualMapR_inl _) (ConstTan.dualMapR_eps _)
    (ConstTan.dualMapR_inl _) (ConstTan.dualMapR_eps _) hx' hx
  have hκ : r ≫ spMap κ = (thick (PowerSeries K₁) I e ≫ spMap (PowerSeries.C (R := K₁))) ≫ epsRed K₁ :=
    (epsRed_dualMapR (m.comp (PowerSeries.C (R := K₁)))).trans (congrArg (· ≫ epsRed K₁) (spMap_comp (PowerSeries.C (R := K₁)) m))
  have hp : (r ≫ xe) ≫ (W.P.U.gt e).pG.left = thick (PowerSeries K₁) I e ≫ eSec W.P.D.toPre.P.A := by
    refine W.spec.1.1.hom_ext ?_ ?_
    · have h2 : (xe ≫ (W.P.U.gt e).pG.left) ≫ W.φ = spMap κ ≫ ν.b.left := (h' 0).1 2
      have h3 := congrArg (r ≫ ·) h2
      simp only [← Category.assoc] at h3
      refine h3.trans ((congrArg (· ≫ ν.b.left) hκ).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hν.1).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) W.he.symm).trans (Category.assoc _ _ _).symm)))))
    · have e₁ : eSec W.P.D.toPre.P.A ≫ W.P.D.toPre.P.A.hom = 𝟙 _ := Over.w η[W.P.D.toPre.P.A]
      have e₂ : (W.P.U.gt e).pG.left ≫ W.P.D.toPre.P.A.hom =
          (thickObj (PowerSeries K₁) I e W.t.G).hom ≫ thick (PowerSeries K₁) I e := Over.w _
      have e₃ : r ≫ s = 𝟙 _ := epsRed_hom
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans ?_)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (Category.comp_id _))).symm
      rw [← Category.assoc, Category.assoc r, hx', e₃, Category.id_comp]
  have key : r ≫ xe = eSec (thickObj (PowerSeries K₁) I e W.t.G) := by
    refine eq_eSec (W.P.U.gt e) _ hp fun y z J' hJ' => ?_
    obtain ⟨x, rfl⟩ := W.e.surjective y
    refine (val_pull hJ' _ _ _).symm.trans (val_eq_one_of_genRelR W.spec.2.1 W.P.D.toPre.P.isLB a.D₀.P.isLB
      (DVR.pullGen_isGen _ _ _ _ ((W.P.U.gt e).t_gen _) xe) (DVR.pullGen_isGen _ _ _ _ (ν.isGen x) _) (h' x) r z
      (fun f => ?_) (fun J hJ => ?_) hJ')
    · refine Eq.trans (Finset.prod_congr rfl fun k _ => ?_) (prod_Oφ_zero (W.P.U.gt e).pG (r ≫ xe) _ hp (W.e x) f)
      exact congrArg (fun q => f q ^ Oinvε k) (Category.assoc _ _ _).symm
    · exact (val_pull hJ _ _ _).trans ((congrArg (fun q => val (ν.s x) q z J) hκ).trans
        ((val_pull hJ _ _ _).symm.trans ((val_corr hJ (hν.2 x) _).trans (val_one _))))
  have h₁ : r ≫ spMap (dualMapR m) = thick (PowerSeries K₁) I e ≫ epsRed (PowerSeries K₁) := epsRed_dualMapR m
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.left) h₁.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) hx.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) key).trans (eSec_fstG I e W.t.G))))))
end GlobalTheory.ArcLieCompare
