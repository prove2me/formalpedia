-- Prove2me | solution 1 for GlobalTheory.T.real_weil_action_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:48.153895+00:00
-- url     : https://prove2.me/submissions/5d4fba65-1d07-4301-9702-b4354000a325

import Mathlib
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonal
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fb.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonalStatement
import Theorems.hex_e4.hex_1e.Thm_GlobalTheory_CompanionTheory_FexTheta_RealSim_piRc_sim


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
theorem _root_.solution : ∀ (n : ℤ) (t : ℝ) (z : ℂˣ) (a : ℝˣ), (a : ℝ) = ‖(z : ℂ)‖ ^ 2 → ∀ (g : GL (Fin 2) ℝ) (x : ℂ),
  piRc (chC n (Complex.I * t)) (dg2 a 1 * g) (PhiInf n) x =
    chC n (Complex.I * t) z * ((‖(z : ℂ)‖ : ℝ) : ℂ) * piRc (chC n (Complex.I * t)) g (PhiInf n) (x * z) := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.RealSim.piRc_sim | exact GlobalTheory.CompanionTheory.FexTheta.RealSim.piRc_sim | (intros; apply GlobalTheory.CompanionTheory.FexTheta.RealSim.piRc_sim <;> assumption)
end _root_.GlobalTheory.T
