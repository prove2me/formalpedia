-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.RealCircle.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:19:18.888226+00:00
-- url     : https://prove2.me/submissions/ccb63902-a3f2-4f29-bea2-ceb6b9e1d82e

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_67.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionUnitRotation
import Theorems.hex_89.hex_7c.Thm_GlobalTheory_CompanionTheory_FexTheta_RealCircle_piRc_circle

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.RealCircle
namespace GlobalTheory.CompanionTheory.FexTheta.RealCircle
theorem _root_.solution : ∀ (n : ℤ) (t : ℝ) (g : GL (Fin 2) ℝ) (x u : ℂ), ‖u‖ = 1 →
    piRc (chC n (Complex.I * t)) g (PhiInf n) (x * u) =
      u ^ (-n) * piRc (chC n (Complex.I * t)) g (PhiInf n) x :=
  fun n t g x u hu => piRc_circle n t g x u hu
end GlobalTheory.CompanionTheory.FexTheta.RealCircle
