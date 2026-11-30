-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:36.508192+00:00
-- url     : https://prove2.me/submissions/d4cfb1e3-2641-4510-bc5a-fd93830f24e9

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} (hle : La₁ ≤ La₂)
    (h : HfInt T La₂) : HfInt T La₁ :=
  fun x hx y hy => h x (hle hx) y (hle hy)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
