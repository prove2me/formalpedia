-- Prove2me | solution 1 for GlobalTheory.PrincipalSections.finrank_secOnR_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:26.073032+00:00
-- url     : https://prove2.me/submissions/1afc70cc-5d8f-4a97-87aa-c68a8bb82cab

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_74.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrankStatement
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
import Theorems.hex_09.hex_83.Thm_GlobalTheory_PrincipalSections_le_one_of_convolution
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_PrincipalSections_exists_fin_affine_cover
import Theorems.hex_f9.hex_60.Thm_GlobalTheory_PrincipalSections_isPullback_mul_snd
import Theorems.hex_16.hex_13.Thm_GlobalTheory_AbLaw_cechLB_homology_finite_of_affine_cover
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_AbLaw_cechLB_homology_zero_equiv_sections
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_70.hex_25.Thm_GlobalTheory_PicZeroVan_exists_fin_affine_cover
import Theorems.hex_6c.hex_09.Thm_GlobalTheory_PicZeroVan_isPullback_mul_snd
import Theorems.hex_71.hex_93.Thm_GlobalTheory_T_finrank_cechLB_homology_extProd_alt
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_T_mumford_bundle_cech_cohomology_finrank
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PrincipalSections
namespace GlobalTheory.PrincipalSections
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K]
    (P : PolAV (Spec (CommRingCat.of K))) : Module.finrank K (SecOnR P.A.hom P.L ⊤) ≤ 1 := by
  obtain ⟨⟨hproj, hsep⟩, -⟩ := GlobalTheory.AbProj.abelian_projective_baseChange K P
  have hpb := isPullback_mul_snd P.A
  have := P.isAb.proper
  have hqc : QuasiCompact P.A.hom := inferInstance
  have hqc₂ : QuasiCompact (snd P.A P.A).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hpb hqc
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  have : CompactSpace (P.A ⊗ P.A).left := QuasiCompact.compactSpace_of_compactSpace (snd P.A P.A).left
  obtain ⟨n, U, hU, hUc⟩ := exists_fin_affine_cover P.A.left
  obtain ⟨m, D, hD, hDc⟩ := exists_fin_affine_cover (P.A ⊗ P.A).left
  have hL' := isLB_pw P.isLB (-1)
  obtain ⟨e⟩ := cechLB_homology_zero_equiv_sections K _ P.A.hom P.L _ U hUc
  rw [← e.finrank_eq]
  refine le_one_of_convolution (fun i => Module.finrank K ((cechLB P.A.hom P.L U).homology i))
    (fun i => Module.finrank K ((cechLB P.A.hom (pw P.L (-1)) U).homology i)) P.g fun k => ?_
  rw [← GlobalTheory.T.finrank_cechLB_homology_extProd_alt K _ _ _ _ _ _ _ P.L (pw P.L (-1)) hpb P.isLB hL' hsep hsep _ U _ U _ D hU hUc hU hUc
    hD hDc (cechLB_homology_finite_of_affine_cover K _ _ _ _ U P.isLB hsep hproj hU hUc)
    (cechLB_homology_finite_of_affine_cover K _ _ _ _ U hL' hsep hproj hU hUc) k, ← GlobalTheory.T.mumford_bundle_cech_cohomology_finrank K P _ D hD hDc k, Over.w]
  have hF : (translDiff P.A P.L (𝟙 P.A)).IsLB := DVR.linComb_isLB _ P.isLB _ _
  obtain ⟨w, hw⟩ := lbIso_of_chartPull (chartTwInv P.L _ _) hF
  exact (HomologicalComplex.homologyMapIso (cechLBCongr _ D
    (isLB_tw (pull_isLB P.isLB _) (pull_isLB hL' _) 1) hF w hw) k).toLinearEquiv.finrank_eq
end GlobalTheory.PrincipalSections
