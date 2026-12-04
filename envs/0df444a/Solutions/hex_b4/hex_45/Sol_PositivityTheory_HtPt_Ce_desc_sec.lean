-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.desc_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:12.53474+00:00
-- url     : https://prove2.me/submissions/a54a553a-01b0-4830-beb0-731e75f83734

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_7e.hex_8c.Thm_PositivityTheory_HtPt_Ce_desc_top
import Theorems.hex_3d.hex_06.Thm_PositivityTheory_HtPt_Ce_surj_res
import Theorems.hex_50.hex_0b.Thm_PositivityTheory_HtPt_Ce_app_topIso
import Theorems.hex_3d.hex_6e.Thm_PositivityTheory_HtPt_Ce_gs_topIso
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out.TLinPf
variable {X Y Z : Scheme.{0}}
variable (Q : X ⟶ Y) [Flat Q] [Surjective Q]
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution [QuasiCompact Q] (U : Y.Opens) (s : Γ(X, Q ⁻¹ᵁ U))
    (h : ∀ (Z : Scheme.{0}) (r r' : Z ⟶ X), r ≫ Q = r' ≫ Q → ∀ z, r z ∈ Q ⁻¹ᵁ U → gs r z _ s = gs r' z _ s) :
    ∃ v : Γ(Y, U), (Q.app U).hom v = s := by
  have := surj_res Q U
  obtain ⟨v, hv⟩ := desc_top (Q ∣_ U) ((Q ⁻¹ᵁ U).topIso.inv.hom s) fun {Z} y1 y2 e => fn_ext fun z _ => by
    have e1 := gs_pull (𝟙 Z) y1 z ⊤ trivial ((Q ⁻¹ᵁ U).topIso.inv.hom s)
    have e2 := gs_pull (𝟙 Z) y2 z ⊤ trivial ((Q ⁻¹ᵁ U).topIso.inv.hom s)
    rw [Category.id_comp, gs_topIso] at e1 e2
    refine e1.trans ((h Z _ _ ?_ z (y1 z).2).trans e2.symm)
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, reassoc_of% e]
  refine ⟨U.topIso.hom.hom v, (ConcreteCategory.bijective_of_isIso (Q ⁻¹ᵁ U).topIso.inv).1 ?_⟩
  refine (congrArg (fun q => q.hom (U.topIso.hom.hom v)) (app_topIso Q U)).trans ?_
  rw [← hv]
  exact congrArg (Q ∣_ U).appTop.hom (Iso.hom_inv_id_apply U.topIso v)
end PositivityTheory.HtPt.Ce
