-- Prove2me | solution 1 for GlobalTheory.T.product_character_norm_one_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:22:42.762284+00:00
-- url     : https://prove2.me/submissions/028a1eb5-663a-4d6d-97d4-407b2d354c62

import Mathlib
import Definitions.hex_4e.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductCharacterNormOneTrivial
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_5c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwistStatement
import Definitions.hex_01.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionUnitRotationStatement
import Definitions.hex_ad.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacterStatement
import Definitions.hex_4a.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormEqualsComplexAbsSqStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
import Definitions.hex_77.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductCharacterNormOneTrivialStatement
import Theorems.hex_88.hex_36.Thm_GlobalTheory_CompanionTheory_FexTheta_TermZero_finprod_character_norm_one_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
  ∀ (DK : DatK K) (c : HeckeCharacter K) (n : ℤ) (t : ℝ) (S : Finset (PlK K)), AdmK DK c n t S →
  ∀ M : ∀ v : Pl, LM c v, AdmM M → ∀ g : G2, thT n t M g 0 ≠ 0 → ∀ κ ∈ K1 K, ∏ᶠ v, (M v).ct (k1 (M v) κ) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.TermZero.finprod_character_norm_one_eq_one | exact GlobalTheory.CompanionTheory.FexTheta.TermZero.finprod_character_norm_one_eq_one | (intros; apply GlobalTheory.CompanionTheory.FexTheta.TermZero.finprod_character_norm_one_eq_one <;> assumption)
end _root_.GlobalTheory.T
