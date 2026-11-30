-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.smoothingCost_signed_change
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:01:14.363174+00:00
-- url     : https://prove2.me/submissions/480d6be4-0167-4302-8409-0d4426db43a2

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_48.hex_69.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_signed_invariant
import Theorems.hex_a1.hex_29.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_add
import Theorems.hex_b8.hex_36.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_smul


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p r theta chi : ℝ} (hp : 2 < p)
    (hr : r ≠ 0) (kernel : SmoothingKernelData p d)
    (hphi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x v : Point d) :
    smoothingCost kernel chi (fun z ↦ ell (Q z)) x v =
    smoothingCost kernel chi ell (Q x) (Q v) := by
  unfold smoothingCost
  change ell (Q (x + v)) + chi * kernel.phi ((1 / chi) • v) =
    ell (Q x + Q v) + chi * kernel.phi ((1 / chi) • Q v)
  rw [signedLpSymmetry_Q_add hsym]
  have hscale : Q ((1 / chi) • v) = (1 / chi) • Q v :=
    signedLpSymmetry_Q_smul hsym _ _
  rw [hphi, ← hscale, lowerKernelPhi_signed_invariant hp hr hsym]
end V7.Stage5AboveTwoLowerS5A2Envelope
