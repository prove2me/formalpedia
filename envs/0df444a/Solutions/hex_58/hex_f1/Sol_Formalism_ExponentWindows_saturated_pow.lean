-- Prove2me | solution 1 for Formalism.ExponentWindows.saturated_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:04:11.900906+00:00
-- url     : https://prove2.me/submissions/061feeb2-749e-49bf-af7e-899d6e7765ce

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (V : Submodule O (Fin r → O)) (hV : Saturated ϖ V) (n : ℕ)
    (v : Fin r → O) (h : ϖ ^ n • v ∈ V) : v ∈ V := by
  induction n generalizing v with
  | zero => simpa using h
  | succ n ih =>
    exact ih v (hV _ (by rwa [smul_smul, ← pow_succ']))
end Formalism.ExponentWindows
