-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.idem_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:24.395312+00:00
-- url     : https://prove2.me/submissions/f127af91-f27f-4f2c-80dc-1772d056f3ba

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinFam
theorem _root_.solution (d : ℕ) : idem d * idem d = idem d := by
  ext1
  simp [idem]
end GlobalTheory.ZarhinFam
