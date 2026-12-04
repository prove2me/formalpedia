-- Prove2me | solution 1 for GlobalTheory.Frames.TestDescent.eq_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:12:24.700419+00:00
-- url     : https://prove2.me/submissions/7d37b32f-6735-4698-9c09-8b4a6cbf6932

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFactorOpenImmersion
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliPointFromFgSubalgebra
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFgSubalgebraDescAway
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMapStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatricesStatement
import Definitions.hex_4b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePointStatement
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChangeStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRingStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFrameTestRingStatement
import Definitions.hex_66.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPointsStatement
import Definitions.hex_c3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameEqOfBaseChangeInjectiveStatement
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointsGluePrincipalCoverStatement
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Theorems.hex_21.hex_ce.Thm_GlobalTheory_Frames_TestDescent_eq_of_away
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ab.hex_61.Thm_GlobalTheory_T_existsUnique_frameChangeByMatrices
import Theorems.hex_f9.hex_85.Thm_GlobalTheory_T_frameChangeByMatrices_refl_and_comp
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_T_frameChange_comm_baseChange
import Theorems.hex_87.hex_6c.Thm_GlobalTheory_T_frameChange_exists_unique_of_same_point
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.TestDescent
open GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Frames.TestDescent
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] {n : ℕ} (h : Fin n → S)
    (hs : Ideal.span (Set.range h) = ⊤) (y y' : FrPt Xo c S) (hx : y'.x = y.x)
    (z : ∀ i, FrPt Xo c (Localization.Away (h i)))
    (hy : ∀ i, FrMap (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))) y (z i))
    (hy' : ∀ i, FrMap (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))) y' (z i)) : y = y' := by
  obtain ⟨g, a, -, hga⟩ := (GlobalTheory.T.frameChange_exists_unique_of_same_point E H Dw l Xo c S y y').1 hx
  have key := fun i => (GlobalTheory.T.frameChange_exists_unique_of_same_point E H Dw l Xo c _ (z i) (z i)).2 _ _ _ _
    ((GlobalTheory.T.frameChange_comm_baseChange E H Dw l Xo c S _ _ y y' (z i) (z i) g a hga (hy i)).1 (hy' i))
    (GlobalTheory.T.frameChangeByMatrices_refl_and_comp E H Dw l Xo c _ (z i) (z i) (z i)).1
  have hg : g = fun _ => 1 := by
    funext τ
    ext p q
    refine eq_of_away h hs _ _ fun i => ?_
    have := congrFun (congrFun (congrFun (key i).1 τ) p) q
    simp only [Matrix.map_apply, IsScalarTower.coe_toAlgHom'] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have ha : a = 1 := by
    ext
    refine eq_of_away h hs _ _ fun i => ?_
    have := (key i).2
    simpa using this
  subst hg ha
  exact (GlobalTheory.T.existsUnique_frameChangeByMatrices E H Dw l Xo c S y (fun _ => 1) 1 (fun _ => by simp)).unique
    (GlobalTheory.T.frameChangeByMatrices_refl_and_comp E H Dw l Xo c _ y y y).1 hga
end GlobalTheory.Frames.TestDescent
