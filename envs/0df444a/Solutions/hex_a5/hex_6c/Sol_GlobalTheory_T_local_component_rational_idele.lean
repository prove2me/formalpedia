-- Prove2me | solution 1 for GlobalTheory.T.local_component_rational_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:11.709495+00:00
-- url     : https://prove2.me/submissions/b3d84541-0fbe-4eea-835f-368c9c1d761c

import Mathlib
import Definitions.hex_d1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdele
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Theorems.hex_94.hex_85.Thm_GlobalTheory_CompanionTheory_FexTheta_lc_pri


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
theorem _root_.solution : ∀ (v : Pl) (α : ℚˣ), ((Ad3.R.lc v (pri α) : (Qv v)ˣ) : Qv v) = (((α : ℚˣ) : ℚ) : Qv v) := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.lc_pri | exact GlobalTheory.CompanionTheory.FexTheta.lc_pri | (intros; apply GlobalTheory.CompanionTheory.FexTheta.lc_pri <;> assumption)
end _root_.GlobalTheory.T
