-- Prove2me | solution 1 for GlobalTheory.UChart.exists_sab_pelUnif_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:22:26.375318+00:00
-- url     : https://prove2.me/submissions/9a3e9ffc-97f5-4ab2-aa0d-3d5aeb2c6d0c

import Mathlib
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
import Definitions.hex_99.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationCompleteNormalBaseStatement
import Definitions.hex_c8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtensionToUniformisedSemiAbeliaStatement
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationRingActionAdjointCubeBundle
import Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormDataStatement
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNorm
import Theorems.hex_ec.hex_01.Thm_GlobalTheory_UChart_w_zero_mul_conj_eq_norm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_9d.Thm_GlobalTheory_CMSpreadCompare_cmHost_bar_halfIntegerGenerator
import Theorems.hex_b7.hex_fd.Thm_GlobalTheory_CM_Test_cmHost_bar_halfIntegerGenerator
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_90.hex_d4.Thm_GlobalTheory_CompRat_ConjIsometry_cmHost_bar_halfIntegerGenerator
import Theorems.hex_12.hex_31.Thm_GlobalTheory_ConjSplit_cmHost_bar_halfIntegerGenerator
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_PowTauBalanced_act
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_Mum_UnifAdjoint_lbIso_cubeLB_star
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_6c.hex_91.Thm_GlobalTheory_PhiOperatorCompare_hG
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_3b.hex_56.Thm_GlobalTheory_T_exists_ringAction_extension_to_uniformised_semiAbelian
import Theorems.hex_9f.hex_db.Thm_GlobalTheory_T_hasSemiAbelianUniformisation_complete_normal_base
import Theorems.hex_43.hex_31.Thm_GlobalTheory_T_lbIso_cubeLB_of_even_norm
import Theorems.hex_34.hex_38.Thm_GlobalTheory_TauValues_even_iff
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_isSymmetric_of_symmetry_generator
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.UChart
namespace GlobalTheory.UChart
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type)
    [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (D : DegData R (maximalIdeal R))
    [inst : Module (𝓞 E) D.toPre.X] (oD : letI := H.starRing; D.toPre.OAct (𝓞 E))
    (hw : letI := H.starRing; TraceFormTwistIso D.toPre oD H.w0) :
    ∃ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t), P.D = D ∧ HEq P.mod inst ∧ HEq P.oD oD := by
  letI := H.starRing
  obtain ⟨G, iG, cG, A, hG, ⟨U⟩⟩ := GlobalTheory.T.hasSemiAbelianUniformisation_complete_normal_base R hR D
  obtain ⟨oA, oG, hl⟩ := GlobalTheory.T.exists_ringAction_extension_to_uniformised_semiAbelian R hR D A G hG U (𝓞 E) oD
  have hd := H.d_mod
  let t : SAB H (Sp R) :=
    { G := G
      semi := hG
      act := ofRingAct oG
      PP := U.LG
      cub := U.cubG
      sym := GlobalTheory.isSymmetric_of_symmetry_generator U.LG U.symG U.symG_gen U.symG_rig
      adj := fun a => GlobalTheory.Mum.UnifAdjoint.lbIso_cubeLB_star R hR.1 D A G hG U (𝓞 E) oD oA oG hl a
      prim := GlobalTheory.T.lbIso_cubeLB_of_even_norm R hR D A G hG U (𝓞 E) oD oA oG hl H.w0 ((H.d + 1) / 4)
        (by show H.w0 + H.bar H.w0 = 1; rw [GlobalTheory.HostModel.cmHost_bar_halfIntegerGenerator, add_sub_cancel]) (w_zero_mul_conj_eq_norm H) (by omega)
        (Nat.even_iff.2 (by omega)) hw }
  exact ⟨t, ⟨D, oD, A, oA, U, rfl, hl, hw⟩, rfl, HEq.rfl, HEq.rfl⟩
end GlobalTheory.UChart
