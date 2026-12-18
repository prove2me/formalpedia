-- Prove2me | solution 1 for GlobalTheory.EvenTransl.symVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:53.365704+00:00
-- url     : https://prove2.me/submissions/ebc24f91-7a8c-4667-9828-01d04bbf8f86

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Definitions.hex_32.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenCubicalTrivialisationLiftNilpotent
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_7b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericFibreCardTorsionCubicalPairingPerfect
import Definitions.hex_6e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueBiTriv
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalWeilPairingEqAbelianPartImage
import Definitions.hex_d8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivOfIsLBSplitTorus
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubTriv
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_39.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoTranslateEvenCubicalBundle
import Theorems.hex_db.hex_d3.Thm_GlobalTheory_EvenTransl_exists_shift
import Theorems.hex_54.hex_51.Thm_GlobalTheory_EvenTransl_sgn_inv
import Theorems.hex_49.hex_18.Thm_GlobalTheory_EvenTransl_nonempty_cubTriv
import Theorems.hex_e4.hex_57.Thm_GlobalTheory_EvenTransl_val_level
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_62.hex_72.Thm_GlobalTheory_CompletePoint_fn_eq_of_thick
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8b.hex_5c.Thm_GlobalTheory_LinDescent_FunctionsAreInvariants_unit_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d6.hex_6e.Thm_GlobalTheory_SectionCount_PolyHom_exists_shift
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_f7.hex_39.Thm_GlobalTheory_UU_ImagePairing_fn_eq_of_thick
import Theorems.hex_66.hex_7a.Thm_GlobalTheory_UU_SchurComp_exists_shift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_71.hex_97.Thm_GlobalTheory_UU_TowerEx_isNilpotent_max
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_UU_exists_isLevelCP
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTransl
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (FormalTorus Lv pr)
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
  {X : Type} [AddCommGroup X]
set_option hygiene false in
local notation "𝔪" => IsLocalRing.maximalIdeal R
variable [Module.Free ℤ X] [Module.Finite ℤ X] {i₀ : splitTorus (Lv 𝔪 0) X ⟶ thickObj R 𝔪 0 G} (F : FormalTorus 𝔪 i₀)
  {t : (Multiplicative X →* ℤˣ) →* (𝟙_ (Over (Sp R)) ⟶ G)}
  (ht : ∀ φ e, (thick R 𝔪 e ≫ (t φ).left : Lv 𝔪 e ⟶ _) = (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ ≫ F.i e).left ≫ pr 𝔪 e G)
include ht
namespace GlobalTheory.EvenTransl
theorem _root_.solution [IsAdicComplete 𝔪 R] {P : CP G} {w : (Multiplicative X →* ℤˣ) → Γ(Sp R, ⊤)ˣ}
    (hw : ∀ φ, SymVal P (t φ).left (w φ)) (φ φ') : w (φ * φ') = w φ * w φ' := by
  refine Units.ext (ImagePairing.fn_eq_of_thick 𝔪 _ _ fun e => ?_)
  have := F.hom e
  obtain ⟨Pe, hP⟩ := exists_isLevelCP 𝔪 e P
  obtain ⟨σ⟩ := nonempty_cubTriv (TowerEx.isNilpotent_max e) Pe (F.i e)
  obtain ⟨χ, hχ⟩ := exists_shift σ
  have k : ∀ φ, Units.map (thick R 𝔪 e).appTop.hom.toMonoidHom (w φ) = (chV (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ) χ)⁻¹ :=
    fun φ => unit_ext fun z _ => by
      obtain ⟨J, hJ⟩ := exists_good_pt Pe.L.isLB (Z := (𝟙_ (Over (Lv 𝔪 e))).left) z
      have a := hχ _ (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ) z J hJ
      rw [← map_inv, sgn_inv, ← _root_.mul_assoc, val_level hP (hw φ)
        (by rw [← GrpObj.inv_comp, ← map_inv, sgn_inv]) (thick R 𝔪 e) (ht φ e) z J hJ] at a
      exact (gm_top _ z _).symm.trans ((eq_inv_of_mul_eq_one_right (mul_eq_right.1 a.symm)).trans (map_inv _ _).symm)
  have l : Units.map (thick R 𝔪 e).appTop.hom.toMonoidHom (w (φ * φ')) =
      Units.map (thick R 𝔪 e).appTop.hom.toMonoidHom (w φ * w φ') := by
    have c : chV (sgnPt (𝟙_ (Over (Lv 𝔪 e))) (φ * φ')) χ =
        chV (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ) χ * chV (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ') χ := by rw [map_mul, chV_mul]
    exact ((k _).trans ((congrArg (·⁻¹) c).trans (mul_inv _ _))).trans
      ((congrArg₂ (· * ·) (k φ) (k φ')).symm.trans (map_mul _ _ _).symm)
  exact congrArg Units.val l
end GlobalTheory.EvenTransl
