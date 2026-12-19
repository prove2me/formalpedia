-- Prove2me | solution 1 for UpperTheory.Gal.TypesAndIwahori.loc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:51:57.931464+00:00
-- url     : https://prove2.me/submissions/24eafe5c-54f1-442b-88ba-dab669cf6c4d

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_1a.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnMixed
import Definitions.hex_96.hex_bf.Def_Development_WeilBound_CoreStatements_TotallyDisjointProducts_SLGLProductIrreducibility_TdpFill
import Definitions.hex_95.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MoyPrasadJacquetIso
import Definitions.hex_c0.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfIsSubquotient
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_36.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_LocHolds
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_49.hex_8b.Thm_GlobalTheory_CompanionTheory_GeoLink_geometricLemma
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_CompanionTheory_MoyPrasadTop_moyPrasadJacquetIso
import Theorems.hex_89.hex_77.Thm_GlobalTheory_DepthZeroJac_depthZeroJacquetInjective
import Theorems.hex_86.hex_65.Thm_GlobalTheory_DepthZeroPass_depthZeroInduction
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_fa.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_geometricLemma
import Theorems.hex_05.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__totallyDisjointProductIrreducible_of_parts_6f9d3e51fa2f
import Theorems.hex_40.hex_b7.Thm_PositivityTheory_Groth_grothendieckRingPolynomial_of_seg
import Theorems.hex_b5.hex_7d.Thm_PositivityTheory_RgGu_segmentRepresentation
import Theorems.hex_ca.hex_57.Thm_PositivityTheory_SlGl_totallyDisjointProductIrreducible_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
namespace UpperTheory.Gal.TypesAndIwahori
theorem _root_.solution : Loc := by
  have geo := UpperTheory.Lit.Mix.geometricLemma
  have bz := GlobalTheory.bernsteinZelevinskyFiniteness_holds
  have zel := UpperTheory.Lit.Mix.polynomialRing
  have seg := PositivityTheory.RgGu.segmentRepresentation
  exact
    { bz := bz
      geo := geo
      zel := zel
      disj := PositivityTheory.SlGl.totallyDisjointProductIrreducible_of_parts geo seg
        (PositivityTheory.Groth.grothendieckRingPolynomial_of_seg seg)
      mp := GlobalTheory.CompanionTheory.MoyPrasadTop.moyPrasadJacquetIso
      dzi := GlobalTheory.DepthZeroPass.depthZeroInduction geo bz zel
      dzj := GlobalTheory.DepthZeroJac.depthZeroJacquetInjective }
end UpperTheory.Gal.TypesAndIwahori
