-- Prove2me | solution 1 for GlobalTheory.UPel.HT.ES.KerUPart.exists_zeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:51.862847+00:00
-- url     : https://prove2.me/submissions/a7d1d116-69d8-499d-b433-0436fed03dfc

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
import Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
import Definitions.hex_d7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroOfIsUnit
import Theorems.hex_07.hex_23.Thm_GlobalTheory_UPel_HT_ES_KerUPart_comp_mulN
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_30.hex_5e.Thm_GlobalTheory_HTTorsRep_mono_of_unit
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_5f.hex_2b.Thm_GlobalTheory_MulUnramified_comp_mulN
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_ZJ_OmTest_comp_mulN
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_ab.hex_fb.Thm_GlobalTheory_isOpenImmersion_and_isClosedImmersion_of_section_of_etale
import Theorems.hex_d6.hex_51.Thm_P2M_GlobalTheory_HTTorsRep_mono___42ea14b6cd20
import Theorems.hex_36.hex_d7.Thm_P2M_GlobalTheory_HTTorsRep_torsEta___329c851d6ab5
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerUPart
variable {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.ES.KerUPart
theorem _root_.solution {B Z : Over S} [GrpObj B] [IsCommMonObj B] (hB : IsAbelianScheme B) {n : ℕ}
    (hn : IsUnit (n : Γ(S, ⊤))) (g : Z ⟶ B) (hg : g ^ n = 1) :
    ∃ (Y : Over S) (j : Y ⟶ Z), Mono j ∧ IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧
      ∀ (W : Over S) (y : W ⟶ Z), (∃ z, z ≫ j = y) ↔ y ≫ g = 1 := by
  obtain ⟨-, hf, he⟩ := GlobalTheory.GrpTangent.finiteEtale_mulN_torsion B hn
  have hsec := GlobalTheory.isOpenImmersion_and_isClosedImmersion_of_section_of_etale (torsion B n).hom _
    (Over.w (GlobalTheory.HTTorsRep.torsEta (A := B) n))
  have := GlobalTheory.HTTorsRep.mono_of_unit (GlobalTheory.HTTorsRep.torsEta (A := B) n)
  have := GlobalTheory.HTTorsRep.mono_ι (A := B) n
  let g' : Z ⟶ torsion B n := pullback.lift g (toUnit Z) (by rw [comp_mulN, hg]; rfl)
  have hg' : g' ≫ torsion.ι B n = g := pullback.lift_fst _ _ _
  have hP := (IsPullback.of_hasPullback g' (GlobalTheory.HTTorsRep.torsEta n)).map (Over.forget S)
  refine ⟨pullback g' (GlobalTheory.HTTorsRep.torsEta n), pullback.fst _ _, inferInstance,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP.flip hsec.1,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hP.flip hsec.2, fun W y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    rw [← hg', Category.assoc, ← Category.assoc (pullback.fst g' _), pullback.condition, Category.assoc,
      GlobalTheory.HTTorsRep.torsEta_ι, ← Category.assoc, toUnit_unique (z ≫ pullback.snd g' _) (toUnit W)]
    rfl
  · refine ⟨pullback.lift y (toUnit W) ?_, pullback.lift_fst _ _ _⟩
    rw [← cancel_mono (torsion.ι B n), Category.assoc, hg', h, Category.assoc, GlobalTheory.HTTorsRep.torsEta_ι]
    rfl
end GlobalTheory.UPel.HT.ES.KerUPart
