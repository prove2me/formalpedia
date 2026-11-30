-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpNorm_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:15:26.094068+00:00
-- url     : https://prove2.me/submissions/9c4f50f8-5f55-47fb-9d55-25fdf21ba75b

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_fd.hex_77.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpPower_all

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p r : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x : Point d) : O3.lpNorm r (Q x) = O3.lpNorm r x := by
  unfold O3.lpNorm
  rw [signedLpSymmetry_lpPower_all hp hsym]
end V7.Stage5AboveTwoLowerS5A2Envelope
