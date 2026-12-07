-- Prove2me | solution 1 for GlobalTheory.HkAnyField.heckeKer_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:18.016076+00:00
-- url     : https://prove2.me/submissions/feb54f41-ce85-403b-825c-b51045fa1fa6

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_f4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitNatCastUp
import Definitions.hex_df.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSq
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransportStatement
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeFrameIntAnyField
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_HkAnyField_up_injective
import Theorems.hex_1c.hex_88.Thm_GlobalTheory_HkAnyField_weilIs_up
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_HkAnyField_exists_weilIs
import Theorems.hex_72.hex_34.Thm_GlobalTheory_HkAnyField_exists_up
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_ArcPts_Transfer_exists_up
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_e1.hex_ce.Thm_GlobalTheory_FieldPull_exists_up
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_a4.hex_e6.Thm_GlobalTheory_GaloisDescent_exists_up
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_GaloisDescent_up_injective
import Theorems.hex_91.hex_8c.Thm_GlobalTheory_GeneratorPull_exists_up
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_HkIntegral_HkOver_up
import Theorems.hex_ab.hex_08.Thm_GlobalTheory_HkSetDesc_heckeKer_comap
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e9.hex_75.Thm_GlobalTheory_KeyBasis_exists_up
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_QuotientDescent_Equivariant_exists_up
import Theorems.hex_8e.hex_9f.Thm_GlobalTheory_QuotientDescent_up_injective
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_Reg_ChartInhab_exists_up
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HkAnyField
open GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39 GlobalTheory.HkIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
variable {K L : Type} [Field K] [Field L] (φ : K →+* L)
variable {φ} {x x' : Sp K ⟶ Xo.X} {w w' : Sp L ⟶ Xo.X}
variable [IsAlgClosed K]
variable [IsAlgClosed L]
namespace GlobalTheory.HkAnyField
theorem _root_.solution (hw : w = spMap φ ≫ x) (hp : 0 < p) (hpP : (p : 𝓞 E) ∈ P)
    {C : Subgroup (Over.mk w ⟶ Xo.univ.t.G)} (hC : Xo.univ.t.HeckeKer (Over.mk w) Dw P p i C) :
    Xo.univ.t.HeckeKer (Over.mk x) Dw P p i (C.comap (up φ hw)) := by
  refine GlobalTheory.HkSetDesc.heckeKer_comap Dw P p i Xo.univ.t (down φ hw) (up φ hw) (fun _ => rfl) hpP (up_injective hw)
    (fun u hu => (exists_up hw (pow_pos hp 2) u hu).imp fun _ h => h.2) (fun a b ha hb h => ?_) C hC
  obtain ⟨v, hv⟩ := exists_weilIs (pow_pos hp 2) ha hb
  rw [Nat.cast_pow] at hv
  have e := GlobalTheory.weilIs_unique_fieldPoint _ _ _ Xo.univ.t.PP.isLB L w _ _ _ _ 1 (weilIs_up hw hv)
    (by rw [unitOn, map_one]; exact h)
  obtain rfl : v = 1 := Units.ext (φ.injective ((congrArg Units.val e).trans (map_one φ).symm))
  rwa [unitOn, map_one] at hv
end GlobalTheory.HkAnyField
