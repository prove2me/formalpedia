-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:18.759484+00:00
-- url     : https://prove2.me/submissions/99b341e5-bc9a-4e8a-8c19-06e1fb36d940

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
theorem solution (T : Tor D) (La' : AddSubgroup (VC D N N')) :
    HfInt T La' ↔ ∀ x ∈ La', ∀ y ∈ La', Good D (Hf D T x y) := by 
  first | exact Iff.rfl | rfl | simp
