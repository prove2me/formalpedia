-- Prove2me | solution 1 for GlobalTheory.T.component_generic_char_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:31.736816+00:00
-- url     : https://prove2.me/submissions/f63e6db8-1ff1-4c5a-8064-cf9d083d6e33

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericCharZero
import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_f1.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericCharZeroStatement
import Theorems.hex_25.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_CharZeroModel_charZero_function_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω₀ : Type) [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X), IsCptGen ξ₀ → CharZero Ω₀ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CharZeroModel.charZero_function_field | exact GlobalTheory.CompanionTheory.Ar.CharZeroModel.charZero_function_field | (intros; apply GlobalTheory.CompanionTheory.Ar.CharZeroModel.charZero_function_field <;> assumption)
end _root_.GlobalTheory.T
