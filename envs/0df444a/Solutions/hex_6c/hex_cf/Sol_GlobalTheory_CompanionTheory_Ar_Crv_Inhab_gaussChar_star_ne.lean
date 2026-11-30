-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.gaussChar_star_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:55:28.1596+00:00
-- url     : https://prove2.me/submissions/3407aaa8-0f52-4445-8182-3951d2f0cf18

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
attribute [local instance] GlobalTheory.CompanionTheory.Ar.Crv.Inhab.factPrimeFive
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution : gaussChar (star ⟨0, 1⟩) ≠ gaussChar ⟨0, 1⟩ := by
  simp only [gaussChar, Zsqrtd.lift_apply_apply]
  decide
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
