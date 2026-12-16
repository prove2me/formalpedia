-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.dy_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:57:30.910729+00:00
-- url     : https://prove2.me/submissions/0af75b18-839b-4e0e-9846-0158d15850a9

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
import Theorems.hex_ec.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_dy_le_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
theorem _root_.solution (x : ℝ≥0∞) : Monotone fun k => dy k x :=
  monotone_nat_of_le_succ fun k => dy_le_succ k x
end GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
