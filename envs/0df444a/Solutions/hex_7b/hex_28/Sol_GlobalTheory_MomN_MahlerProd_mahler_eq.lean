-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.mahler_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:18.981655+00:00
-- url     : https://prove2.me/submissions/9ad145c1-7495-43c3-93d1-797ad0be0819

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {κ : Type} [Fintype κ]
open MvPolynomial
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (v : κ → V) (f : V → ℂ) (n : κ → ℕ) : mahler v f n = LJ v f (Pn n) := by
  rfl
end GlobalTheory.MomN.MahlerProd
