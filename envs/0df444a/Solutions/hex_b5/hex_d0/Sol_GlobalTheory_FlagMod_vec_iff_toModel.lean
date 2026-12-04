-- Prove2me | solution 1 for GlobalTheory.FlagMod.vec_iff_toModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:43.574784+00:00
-- url     : https://prove2.me/submissions/5431e5e5-cf8c-486a-a08c-0d2777f7fd24

import Mathlib
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppLEInjective
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Theorems.hex_64.hex_c7.Thm_GlobalTheory_FlagMod_toModel_eq_iff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_FlagMod_toModel_injective
import Theorems.hex_d2.hex_22.Thm_GlobalTheory_FlagMod_lieBasis_left
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_FlagMod_vec_apply
import Theorems.hex_96.hex_86.Thm_GlobalTheory_FrameTangent_tv_smul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f7.hex_3b.Thm_GlobalTheory_ModelChart_spMap_dualMapR_id
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Reg_vec_bijective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_f6.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isLieComb_iff
import Theorems.hex_c5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tv_smul
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S S' : Type} [CommRing S] [CommRing S']
variable [Algebra c.F S]
namespace GlobalTheory.FlagMod
theorem _root_.solution {M : MChart Y} {x : Sp S ⟶ Y.X} (h : ⊤ ≤ x ⁻¹ᵁ M.U) {x₀ : Sp S ⟶ Xo.X}
    (Λ : M.Lift (ev x M.U h) x₀) {y : Sp S ⟶ Xo.XF c} (ey : Λ.xF = y) (h₀ : y ≫ pullback.fst _ _ = x₀)
    (hx : y ≫ Y.j = x) (cv : Fin M.n → S) {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (hw : IsTanAt x₀ w) :
    Λ.Vec cv w ↔ toModel Y y h₀ hx hw = vec M x h cv := by
  have fwd : ∀ w (hw : IsTanAt x₀ w), Λ.Vec cv w → toModel Y y h₀ hx hw = vec M x h cv := by
    rintro _ hw ⟨v', u', h1, h2, rfl⟩
    refine (toModel_eq_iff y h₀ hx hw _).2 ⟨u'.left ≫ Λ.m'.φ, ?_, ?_, ?_⟩
    · rw [Category.assoc, Λ.m'.cart.1.w, ← Category.assoc, Over.w, ey]; rfl
    · rw [Category.assoc, ← Λ.liftedChartMap_eq]
    · rw [Category.assoc, ← Λ.matrix_two_by_two_congr]
      have e := congrArg (fun V => V.left) ((PullbackSections.isLieComb_iff Λ.m2.cart cv v' u').1 h2)
      refine e.trans ?_
      have hid : spMap (RingHom.id S) ≫ x = spMap (ev x M.U h) ≫ M.hU.fromSpec :=
        ((congrArg (· ≫ x) (Spec.map_id _)).trans (Category.id_comp _)).trans (spMap_ev x M.hU h).symm
      have hl : ∀ v : TanM x Y.t.G, (tv (tanPull (RingHom.id S) hid v)).left = (tv v).left := fun v =>
        (congrArg (· ≫ (tv v).left) (GlobalTheory.ModelChart.spMap_dualMapR_id S)).trans (Category.id_comp _)
      rw [← hl, vec_apply, map_sum, tv_sum']
      refine congrArg Over.Hom.left (Finset.prod_congr rfl fun j _ => ?_)
      rw [map_smulₛₗ, PullbackSections.tv_smul]
      congr 1
      apply Over.OverMorphism.ext
      rw [hl, lieBasis_left]
      exact h1 j
  refine ⟨fwd w hw, fun e => ?_⟩
  obtain ⟨b1, b2, -⟩ := vec_bijective E H Dw l Xo c O β Y M S _ x₀ Λ
  obtain ⟨w', hw', -⟩ := b1 cv
  rwa [toModel_injective y h₀ hx hw (b2 _ _ hw') (e.trans (fwd w' _ hw').symm)]
end GlobalTheory.FlagMod
