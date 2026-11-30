-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_signed_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:01:32.447658+00:00
-- url     : https://prove2.me/submissions/c1606546-ddbd-46eb-8b0c-40b15214411a

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_a5.hex_08.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpNorm_all
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p r theta : ℝ} (hp : 2 < p)
    (hr : r ≠ 0) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x : Point d) :
    lowerKernelPhi r theta (Q x) = lowerKernelPhi r theta x := by
  rw [lowerKernelPhi_eq_norm_power hr, lowerKernelPhi_eq_norm_power hr,
    show lpNorm r (Q x) = lpNorm r x by
      change O3.lpNorm r (Q x) = O3.lpNorm r x
      exact signedLpSymmetry_lpNorm_all hp hsym x]
end V7.Stage5AboveTwoLowerS5A2Envelope
