-- Prove2me | solution 1 for GlobalTheory.KnownTwist.exists_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:06:17.489141+00:00
-- url     : https://prove2.me/submissions/e7f21a8a-2762-4cf7-bf72-e37db28a145b

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
noncomputable section
open GlobalTheory GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
variable {X X' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {K : Type} [Fintype K]
namespace GlobalTheory.KnownTwist
theorem _root_.solution {A A' B B' : Scheme.{0}} {M : LB A} {M' : LB A'} {N : LB B} {N' : LB B'} (hM : M.IsLB)
    (hM' : M'.IsLB) (hN : N.IsLB) (hN' : N'.IsLB) {F : A' ⟶ A} {G : B' ⟶ B} {φ : B ⟶ A} {φ' : B' ⟶ A'}
    (hsq : φ' ≫ F = G ≫ φ) {u : LB.Iso M' (M.pull F)} {v : LB.Iso N (M.pull φ)} {v' : LB.Iso N' (M'.pull φ')}
    (hu : PGen u) (hv : PGen v) (hv' : PGen v') :
    ∃ w : LB.Iso N' (N.pull G), PGen w ∧ ∀ (Z : Scheme.{0}) (f : Z ⟶ B') (z : Z) j i i' k, φ (G (f z)) ∈ M.U j →
      G (f z) ∈ N.U i → φ' (f z) ∈ M'.U i' → f z ∈ N'.U k →
      gw v (f ≫ G) z j i * gw w f z i k = gw u (f ≫ φ') z j i' * gw v' f z i' k := by
  obtain ⟨c, T⟩ := exists_comp hM' u v' hu hv' hM hN'
  have key : ∀ H : B' ⟶ A, φ' ≫ F = H → ∃ c : LB.Iso N' (M.pull H), PGen c ∧
      ∀ (Z : Scheme.{0}) (f : Z ⟶ B') (z : Z) j i' k, H (f z) ∈ M.U j → φ' (f z) ∈ M'.U i' → f z ∈ N'.U k →
        gw c f z j k = gw u (f ≫ φ') z j i' * gw v' f z i' k := by
    rintro _ rfl
    exact ⟨c, T.pgen_comp hM' hu hv', T⟩
  obtain ⟨c', hc', T'⟩ := key _ hsq
  obtain ⟨w, S⟩ := exists_cancel hM v c' hv hc' hN hN'
  exact ⟨w, S.pgen_cancel hM hv hc', fun Z f z j i i' k a b c d =>
    (S Z f z j i k a b d).symm.trans (T' Z f z j i' k a c d)⟩
end GlobalTheory.KnownTwist
