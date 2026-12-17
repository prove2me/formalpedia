-- Prove2me | solution 1 for GlobalTheory.AbCoh.NoPrimNoeth.abelian_scheme_second_cohomology_finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:03.818962+00:00
-- url     : https://prove2.me/submissions/0919270d-5582-42d9-a984-554eed99dac0

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeAndSquareStatement
import Definitions.hex_24.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyWedgeNoPrimitiveH2Statement
import Definitions.hex_a4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibreStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsConstantAfterBaseChangeOfAbelianSStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1VanishStatement
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullbackStatement
import Definitions.hex_90.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeNoPrimitiveO2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_c1.hex_26.Thm_GlobalTheory_T_abelianSchemeSpecialFibre_cohomology_lift_artinian
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_T_globalFunctionsConstantAfterBaseChange_of_abelianScheme
import Theorems.hex_1e.hex_e9.Thm_GlobalTheory_T_structure_cohomology_residue_field_fibre
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_42.hex_ca.Thm_P2M_GlobalTheory_T_exists_grpObj_isGrpPullback_of_isPullback__f8b8a8210f61
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.NoPrimNoeth
namespace GlobalTheory.AbCoh.NoPrimNoeth
theorem _root_.solution (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    (Module.Finite R (HO2 A.hom) ∧ Module.Projective R (HO2 A.hom)) ∧ StructureSheafH2BaseChange A.hom := by
  have hsm : Smooth A.hom := SmoothOfRelativeDimension.smooth g A.hom
  have H := GlobalTheory.T.structure_cohomology_residue_field_fibre R A.left A.hom hA.proper inferInstance (GlobalTheory.T.globalFunctionsConstantAfterBaseChange_of_abelianScheme R A hA) (by
    intro R' _ _ _ _ k _ _ α hα X' s' φ X₀ s₀ ψ hp w
    obtain ⟨_, -, h1, h2⟩ := GlobalTheory.T.exists_grpObj_isGrpPullback_of_isPullback' R R' (algebraMap R R') A X' s' φ hp
    exact GlobalTheory.T.abelianSchemeSpecialFibre_cohomology_lift_artinian R' (Over.mk s' : Over (Sp R')) g (h1 hA) (h2 g hg) k (α : R' →+* k) hα X₀ s₀ ψ w)
  exact ⟨H.2.1, H.2.2.2⟩
end GlobalTheory.AbCoh.NoPrimNoeth
