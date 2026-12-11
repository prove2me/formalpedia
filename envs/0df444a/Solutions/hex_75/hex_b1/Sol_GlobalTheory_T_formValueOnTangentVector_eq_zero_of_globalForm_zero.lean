-- Prove2me | solution 1 for GlobalTheory.T.formValueOnTangentVector_eq_zero_of_globalForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:58:33.503684+00:00
-- url     : https://prove2.me/submissions/e54e7940-e4a7-4692-94fe-e29fe3a6ac7b

import Mathlib
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZero
import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZeroStatement
import Theorems.hex_70.hex_e7.Thm_GlobalTheory_TanVanish_tanVal_eq_zero_of_cmpForm_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) (v : epsR R ⟶ A) (f : Form (A.hom ≫ 𝟙 (Sp R))), GlobalTheory.CechDR.cmpForm (A.hom ≫ 𝟙 (Sp R)) f = 0 → tanVal v f = 0 := by
  first | exact @GlobalTheory.TanVanish.tanVal_eq_zero_of_cmpForm_eq_zero | exact GlobalTheory.TanVanish.tanVal_eq_zero_of_cmpForm_eq_zero | (intros; apply GlobalTheory.TanVanish.tanVal_eq_zero_of_cmpForm_eq_zero <;> assumption)
end _root_.GlobalTheory.T
