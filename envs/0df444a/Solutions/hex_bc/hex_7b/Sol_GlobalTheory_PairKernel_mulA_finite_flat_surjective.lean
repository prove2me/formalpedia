-- Prove2me | solution 1 for GlobalTheory.PairKernel.mulA_finite_flat_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:04.157152+00:00
-- url     : https://prove2.me/submissions/4b31e644-8302-4122-89b5-477a37f26c97

import Mathlib
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_29.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatOfIsFiniteOfFinitePresentationOfFlatGeometri
import Definitions.hex_d0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulAFiniteFlatSurjective
import Theorems.hex_ef.hex_fe.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_gen
import Theorems.hex_43.hex_16.Thm_GlobalTheory_AbLaw_MulN_isMonHom_mulA
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_40.hex_44.Thm_GlobalTheory_AbLaw_MulN_surjective_of_geomFibres
import Theorems.hex_79.hex_c5.Thm_GlobalTheory_MulFinite_isFinite_mulA
import Theorems.hex_34.hex_f8.Thm_GlobalTheory_MulPull_mulPull_of_cube_of_symm
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
import Theorems.hex_c9.hex_c3.Thm_GlobalTheory_flat_and_surjective_of_isFinite_abelianEnd
import Theorems.hex_ad.hex_07.Thm_GlobalTheory_flat_of_isFinite_of_finitePresentation_of_flat_geometric_fibres
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.FormalSeriesBounds GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PairKernel
open GlobalTheory.KerPow
namespace GlobalTheory.PairKernel
theorem _root_.solution (S : Scheme.{0}) (P : PolAV S) (n : ℕ) (hn : 1 ≤ n) :
    IsFinite (mulA P.A n).left ∧ Flat (mulA P.A n).left ∧ Surjective (mulA P.A n).left := by
  have gi := GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
  have hf : IsFinite (mulA P.A n).left := GlobalTheory.MulFinite.isFinite_mulA
    (GlobalTheory.MulPull.mulPull_of_cube_of_symm GlobalTheory.AbLaw.CubeAssembly.cube_gen
      (GlobalTheory.exists_gen_negLB GlobalTheory.laws_without_cohomology.1)).1 GlobalTheory.laws_without_cohomology.2.2.1 gi S P n hn
  have hc := P.isAb.comm
  have hsm := P.isAb.smooth
  have hm := GlobalTheory.AbLaw.MulN.isMonHom_mulA P.A n
  have hgeo : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S),
      Flat ((Over.pullback t).map (mulA P.A n)).left ∧
        Surjective ((Over.pullback t).map (mulA P.A n)).left := fun K _ _ t =>
    GlobalTheory.flat_and_surjective_of_isFinite_abelianEnd gi K _ (TLinPf.isAb_pullback t P.A P.isAb) _ inferInstance
      (MorphismProperty.of_isPullback (P := @IsFinite) (GlobalTheory.AbLaw.MulN.isPullback_baseChange t _) hf)
  exact ⟨hf, GlobalTheory.flat_of_isFinite_of_finitePresentation_of_flat_geometric_fibres S _ _ _ inferInstance inferInstance
    inferInstance hf fun K _ _ t => (hgeo K t).1,
    GlobalTheory.AbLaw.MulN.surjective_of_geomFibres _ fun K _ _ t => (hgeo K t).2⟩
end GlobalTheory.PairKernel
