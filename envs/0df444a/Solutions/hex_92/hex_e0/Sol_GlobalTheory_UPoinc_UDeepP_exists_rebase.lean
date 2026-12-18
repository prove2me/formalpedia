-- Prove2me | solution 1 for GlobalTheory.UPoinc.UDeepP.exists_rebase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:34:43.398485+00:00
-- url     : https://prove2.me/submissions/e7c8dd6c-5747-4c75-b226-6fa4d8324f92

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_99.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUdeep
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
import Definitions.hex_d1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverModel
import Definitions.hex_c6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliPointCompCompactificationStructure
import Theorems.hex_2d.hex_84.Thm_GlobalTheory_UPoinc_UDeepP_exists_fg_over
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_1c.hex_74.Thm_GlobalTheory_BaseTransition_ded
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_HTLat_Tate_map_injective
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_12.hex_26.Thm_GlobalTheory_SymLevelDescent_isPrimitiveRoot_unitOn_iff
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_TraitOrder_map_injective
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_exists_level_baseChange
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_96.hex_8e.Thm_P2M_GlobalTheory_UPoinc_GSetup_map_unitOn__2d05c5645d81
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UDeepP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}
namespace GlobalTheory.UPoinc.UDeepP
theorem _root_.solution {o₂ o₃ Ω : Type} [CommRing o₂] [CommRing o₃] [Field Ω] [Algebra o₂ Ω] [Algebra o₃ Ω]
    [b₂ : ArithBase o₂ Ω] [b₃ : ArithBase o₃ Ω] (R : Subalgebra o₂ Ω) (hR : R.FG) (P : PolAV (Sp R)) (K : ℕ)
    (ze : o₂ˣ) (ze₃ : o₃ˣ) (hz : algebraMap o₃ Ω ze₃ = algebraMap o₂ Ω ze)
    (lev : Out.Level P K (unitOn (Units.map (algebraMap o₂ R : o₂ →* R) ze))) :
    ∃ (R₃ : Subalgebra o₃ Ω) (ι : R →+* R₃) (P₃ : PolAV (Sp R₃)) (φ : P₃.A.left ⟶ P.A.left), R₃.FG ∧
      (∀ x ∈ R, x ∈ R₃) ∧ (∀ a, ((ι a : R₃) : Ω) = a) ∧ P₃.g = P.g ∧ IsGrpPullback P₃.A P.A (spMap ι) φ ∧
      LBIso P₃.L (P.L.pull φ) ∧
      Nonempty (Out.Level P₃ K (unitOn (Units.map (algebraMap o₃ R₃).toMonoidHom ze₃))) := by
  obtain ⟨hL, -⟩ := GlobalTheory.abelianSchemeLaws_all
  obtain ⟨R₃, hR₃, hle⟩ := exists_fg_over (o₃ := o₃) b₂.ft R hR
  let ι : R →+* R₃ := R.val.toRingHom.codRestrict R₃ fun x => hle _ x.2
  have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  haveI := b₂.ded
  haveI := b₃.ded
  haveI := (Subalgebra.fg_iff_finiteType R).1 hR
  haveI := (Subalgebra.fg_iff_finiteType R₃).1 hR₃
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing o₂ R
  haveI : IsNoetherianRing R₃ := Algebra.FiniteType.isNoetherianRing o₃ R₃
  obtain ⟨P₃, φ, hg, hpb, hlb⟩ := exists_isPolFibre GlobalTheory.laws_without_cohomology.2.2.1 ι P
  have e : Units.map ι.toMonoidHom (Units.map (algebraMap o₂ R : o₂ →* R) ze) =
      Units.map (algebraMap o₃ R₃).toMonoidHom ze₃ := Units.ext (Subtype.ext hz.symm)
  have hprim := (SymLevelDescent.isPrimitiveRoot_unitOn_iff _ _).1 lev.prim
  obtain ⟨lev₃, -⟩ := exists_level_baseChange hL _ _ _ P P₃ φ hpb (LBIso.symm hlb) hg _ _
    (unitOn (Units.map (algebraMap o₃ R₃).toMonoidHom ze₃)) (by rw [GSetup.map_unitOn', e])
    ((SymLevelDescent.isPrimitiveRoot_unitOn_iff _ _).2
      (e ▸ hprim.map_of_injective (f := Units.map ι.toMonoidHom) (Units.map_injective hι))) lev
  exact ⟨R₃, ι, P₃, φ, hR₃, hle, fun _ => rfl, hg, hpb, LBIso.symm hlb, ⟨lev₃⟩⟩
end GlobalTheory.UPoinc.UDeepP
