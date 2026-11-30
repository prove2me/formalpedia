-- Prove2me | solution 1 for GlobalTheory.K4.exp_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:47.452124+00:00
-- url     : https://prove2.me/submissions/8e10dfec-0db0-427d-aa23-288ef99d8c3f

import Mathlib
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4
theorem _root_.solution (X : Tower Ω ε) : Function.Injective X.exp := (X.exp : X.K →+* HahnSeries ℚ Ω).injective
end GlobalTheory.K4
