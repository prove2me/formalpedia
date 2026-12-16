-- Prove2me | solution 1 for GlobalTheory.CharKer.isAdditive_of_isEquivGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:32:40.526988+00:00
-- url     : https://prove2.me/submissions/f97c4e0d-67a6-4cce-af92-e7cee0e9f36f

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMapPairTimesIdentitySnd
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOfInvariantPullbackGeneratorStatement
import Definitions.hex_92.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackLineBundleGeneratorAdditivityDefectStatement
import Definitions.hex_76.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivityDefectGeneratorInvariantSameImageStatement
import Definitions.hex_c5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMapPairTimesIdentityFlatSurjectiveAffineStatement
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLineBundleAdditiveOfEquivariantGenerato
import Theorems.hex_8b.hex_3f.Thm_GlobalTheory_AbDual_isAdditive_of_universal
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_T_additivityDefect_generator_invariant_same_image
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_T_isPullbackLineBundleGenerator_additivityDefect
import Theorems.hex_b3.hex_02.Thm_GlobalTheory_T_lineBundle_trivial_of_invariant_pullback_generator
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_T_prodMapPairTimesIdentity_flat_surjective_affine
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CharKer
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharKer
namespace GlobalTheory.CharKer
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (A A' N T : Over (Sp K)) [GrpObj A] [GrpObj A'] [GrpObj N] (i : N ⟶ A) (q : A ⟶ A') (χ : Γ((N ⊗ T).left, ⊤)ˣ) (M : LB (A' ⊗ T).left) (e : ∀ k, Γ((A ⊗ T).left, (pmap q T).left ⁻¹ᵁ M.U k)ˣ), IsAbelianScheme A → IsAbelianScheme A' → IsMonHom i → IsMonHom q → IsFinite q.left → Flat q.left → Surjective q.left → IsPullback i (toUnit N) q η[A'] → IsCharacter χ → M.IsLB → IsEquivGen i q χ M e → IsAdditive M := by
  intro K _ _ A A' N T _ _ _ i q χ M e hA hA' hi hq hfin hflat hsurj hker hχ hM he
  haveI := hA
  haveI := hq
  haveI : IsCommMonObj A := IsAbelianScheme.comm
  obtain ⟨h₁, h₂, h₃⟩ := GlobalTheory.T.prodMapPairTimesIdentity_flat_surjective_affine _ A A' T q hflat hsurj inferInstance
  exact isAdditive_of_universal hM (GlobalTheory.T.lineBundle_trivial_of_invariant_pullback_generator _ _ (pmap2 q T).left h₁ h₂ h₃ (addBundle M) (addGen q M e)
    (GlobalTheory.T.isPullbackLineBundleGenerator_additivityDefect _ A A' T q M e he.1) (GlobalTheory.T.additivityDefect_generator_invariant_same_image _ A A' N T i q χ M e hi hker hχ he))
end GlobalTheory.CharKer
