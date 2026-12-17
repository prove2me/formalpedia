-- Prove2me | solution 1 for GlobalTheory.DualCon.ProdGlue.hasRepAF_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:33:29.620619+00:00
-- url     : https://prove2.me/submissions/e40384a5-376d-4b3c-a605-f18756141aa1

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_82.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPicardGlueFiniteDisjointCoverStatement
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionWhiskerLeftRangePreimageSndStatement
import Definitions.hex_2a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSmoothGeomConnectedSigmaDescDisjointCoverStatement
import Definitions.hex_07.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetsInAffineOpenFiniteCoproductStatement
import Definitions.hex_25.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFinAffineOfIsoStatement
import Definitions.hex_7d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiDisjointOpenCoverFactorsStatement
import Definitions.hex_94.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyOfDisjointOpenPiecesStatement
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointDisjointUnionRepresentingAdditiveFamiStatement
import Definitions.hex_28.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDisjointUnionRepresentingFamilyUniqueStatement
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepOfFiniteProductAlgebras
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_DualCon_ProdGlue_hasRepAF_of_disjoint_cover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c6.hex_76.Thm_GlobalTheory_T_hasProperSmoothDualRepresentativeFinAffine_of_iso
import Theorems.hex_e5.hex_13.Thm_GlobalTheory_T_spec_pi_disjoint_open_cover_factors
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.ProdGlue
namespace GlobalTheory.DualCon.ProdGlue
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → ∀ (n : ℕ) (D : Fin n → Type) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)], (∀ i, HasRepAF A g (Over.mk (spMap (algebraMap R (D i))))) → HasRepAF A g (Over.mk (spMap (algebraMap R (∀ i, D i)))) := by
  intro R _ A _ g _ n D _ _ h
  obtain ⟨V, hcov, hdisj, he⟩ := GlobalTheory.T.spec_pi_disjoint_open_cover_factors R n D
  exact hasRepAF_of_disjoint_cover A g (Over.mk (spMap (algebraMap R (∀ i, D i)))) V hcov hdisj
    (fun i => GlobalTheory.T.hasProperSmoothDualRepresentativeFinAffine_of_iso A g (he i).some.symm (h i))
end GlobalTheory.DualCon.ProdGlue
