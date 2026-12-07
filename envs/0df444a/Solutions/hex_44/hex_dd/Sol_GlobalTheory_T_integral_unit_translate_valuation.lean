-- Prove2me | solution 1 for GlobalTheory.T.integral_unit_translate_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:47.006524+00:00
-- url     : https://prove2.me/submissions/2b63166c-5157-43e3-8d95-cd4157d75645

import Mathlib
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_84.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuationStatement
import Theorems.hex_63.hex_44.Thm_GlobalTheory_CompanionTheory_FexTheta_torusAverage_shift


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
theorem _root_.solution : ∀ (Sv : Finset Pl) (f : ∀ v : Pl, (Qv v)ˣ → ℂ), (∀ v ∉ Sv, ∀ x, ∀ e ∈ unQ v, f v (x * e) = f v x) →
  ∀ (k : ∀ v : Pl, (Qv v)ˣ) (m' : Pl →₀ ℤ), (∀ v, ord ((k v : (Qv v)ˣ) : Qv v) = m' v) → ∀ m : Pl →₀ ℤ,
    ∫ u, ∏ᶠ v, f v (tu Sv m u v * k v) ∂muU Sv = ∫ u, ∏ᶠ v, f v (tu Sv (m + m') u v) ∂muU Sv := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.torusAverage_shift | exact GlobalTheory.CompanionTheory.FexTheta.torusAverage_shift | (intros; apply GlobalTheory.CompanionTheory.FexTheta.torusAverage_shift <;> assumption)
end _root_.GlobalTheory.T
