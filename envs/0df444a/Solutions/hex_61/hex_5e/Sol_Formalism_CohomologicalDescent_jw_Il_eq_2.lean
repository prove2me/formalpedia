-- Prove2me | solution 2 for Formalism.CohomologicalDescent.jw_Il_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:51:42.944709+00:00
-- url     : https://prove2.me/submissions/a3904fbb-95fc-480a-a1a0-370ed273cddd

import Mathlib
import Definitions.hex_1f.hex_dd.Def_Formalism_PieriBlockIdeals_Statement
import Definitions.hex_a2.hex_3b.Def_Formalism_PieriBlockIdeals_StatementC
import Definitions.hex_c4.hex_d0.Def_Formalism_PieriBlockIdeals_JointCW5
import Definitions.hex_71.hex_82.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LabelSumNeedsLeFalse
import Definitions.hex_fd.hex_12.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointCorollaryFiveBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent
open Formalism.RankGapBounds.ChebyshevFactorialBounds
theorem solution {ι : Type} (D : Data ι) (τ : ι) (l : ℕ) :
    IlInd l (D.xlo τ) (D.xhi τ) (D.maxB τ) = D.Icl τ l := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
