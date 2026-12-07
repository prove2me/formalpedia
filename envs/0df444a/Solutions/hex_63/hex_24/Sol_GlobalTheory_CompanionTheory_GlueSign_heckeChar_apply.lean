-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlueSign.heckeChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:08.159628+00:00
-- url     : https://prove2.me/submissions/deb05eb0-cd67-4441-9a46-7b5574354b40

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Theorems.hex_5d.hex_d8.Thm_GroundTheory_Global_charBar_restrictNormalHom
import Theorems.hex_09.hex_1d.Thm_GroundTheory_Global_heckeCharacterOfChar_apply
import Theorems.hex_ec.hex_e3.Thm_GroundTheory_Global_reciprocityMap_intermediateField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.charBar_restrictNormalHom



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlueSign
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GlobalTheory.CompanionTheory.GlueSign
theorem _root_.solution (c : IdeleClassGroup ℚ) :
    ((Quadratic.heckeChar K c : Circle) : ℂ) = Quadratic.galChar K (reciprocityMap ℚ K c) := by
  rw [Quadratic.heckeChar, heckeCharacterOfChar_apply, reciprocityMap_intermediateField,
    ← charBar_restrictNormalHom (Quadratic.galChar K) (reciprocityMap ℚ K c)]
  rfl
end GlobalTheory.CompanionTheory.GlueSign
