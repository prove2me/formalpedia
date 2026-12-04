-- Prove2me | solution 1 for GlobalTheory.KeyFam.SameLam.lbIso_pull_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:41.277848+00:00
-- url     : https://prove2.me/submissions/86b802d7-d4aa-4653-9cfa-eefae5d01328

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull
namespace GlobalTheory.KeyFam.SameLam
theorem _root_.solution {W Y X Z : Scheme.{0}} {L : LB X} {M : LB Z} {a : Y ⟶ X} {b : Y ⟶ Z} (j : W ⟶ Y)
    (hL : L.IsLB) (hM : M.IsLB) :
    LBIso ((L.pull a).pull j) ((M.pull b).pull j) ↔ LBIso (L.pull (j ≫ a)) (M.pull (j ≫ b)) := by
  have k₁ := lbIso_pull_comp (⟨idIso _, idIso_isGen (pull_isLB hL a)⟩ : LBIso (L.pull a) (L.pull a)) j
  have k₂ := lbIso_pull_comp (⟨idIso _, idIso_isGen (pull_isLB hM b)⟩ : LBIso (M.pull b) (M.pull b)) j
  have a₁ := pull_isLB (pull_isLB hL a) j
  have a₂ := pull_isLB (pull_isLB hM b) j
  have b₁ := pull_isLB hL (j ≫ a)
  have b₂ := pull_isLB hM (j ≫ b)
  exact ⟨fun h => LBIso.trans b₁ a₁ b₂ k₁.symm (LBIso.trans a₁ a₂ b₂ h k₂),
    fun h => LBIso.trans a₁ b₁ a₂ k₁ (LBIso.trans b₁ b₂ a₂ h k₂.symm)⟩
end GlobalTheory.KeyFam.SameLam
