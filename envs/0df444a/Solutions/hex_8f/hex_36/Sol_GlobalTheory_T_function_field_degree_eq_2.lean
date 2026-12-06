-- Prove2me | solution 2 for GlobalTheory.T.function_field_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:08.368716+00:00
-- url     : https://prove2.me/submissions/4c02bfcf-07fc-4a57-9bc8-ca21ce7e7848

import Mathlib
import Definitions.hex_aa.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDegreeEq
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_99.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDegreeEqStatement
import Theorems.hex_26.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_geoNum_one_eq_coordDeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [GroundTheory.FunctionField.IsFunctionField (ZMod p) K] (C : ACurve K) (w : (Σ k, J k) → K) (a : B → ℤ), IsFFCurve (ZMod p) C → Birational w → (∀ k, ∃ c, w ⟨k, c⟩ ≠ 0) → geoNum 1 (mCoordIdeal w) (fun _ => a) = coordDeg C w a := by
  first | exact @GlobalTheory.CompanionTheory.Ar.GeoDeg.geoNum_one_eq_coordDeg | exact GlobalTheory.CompanionTheory.Ar.GeoDeg.geoNum_one_eq_coordDeg | (intros; apply GlobalTheory.CompanionTheory.Ar.GeoDeg.geoNum_one_eq_coordDeg <;> assumption)
end _root_.GlobalTheory.T
