-- Prove2me | solution 1 for GlobalTheory.ExtOne.sum_one_smul_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:23.132306+00:00
-- url     : https://prove2.me/submissions/6f3364cd-0e4a-4116-89e3-ff663199ddde

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ExtOne
namespace GlobalTheory.ExtOne
theorem _root_.solution {m : ℕ} (i : Fin m) (x : Ext m) :
    ∑ k, (1 : Matrix (Fin m) (Fin m) ℂ) i k • wedge k x = wedge i x := by
  simp [Matrix.one_apply, ite_smul]
end GlobalTheory.ExtOne
