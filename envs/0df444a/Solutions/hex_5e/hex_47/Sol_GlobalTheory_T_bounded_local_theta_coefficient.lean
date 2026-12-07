-- Prove2me | solution 1 for GlobalTheory.T.bounded_local_theta_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:29:09.968426+00:00
-- url     : https://prove2.me/submissions/96d4f3fc-7cdf-46bc-b20e-b097ee573c18

import Mathlib
import Definitions.hex_19.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficient
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_5a.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficientStatement
import Theorems.hex_3a.hex_38.Thm_GlobalTheory_CompanionTheory_FexBound_bounded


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K), ∃ C : ℝ, ∀ x, ‖fL L g ξ x‖ ≤ C := by
  first | exact @GlobalTheory.CompanionTheory.FexBound.bounded | exact GlobalTheory.CompanionTheory.FexBound.bounded | (intros; apply GlobalTheory.CompanionTheory.FexBound.bounded <;> assumption)
end _root_.GlobalTheory.T
