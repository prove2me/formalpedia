-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_signed_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:46:33.840601+00:00
-- url     : https://prove2.me/submissions/feab3015-554b-4cc5-94c1-4f2373b4abb6

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_1e.hex_db.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpLinearMap_surjective
import Theorems.hex_ba.hex_22.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_smoothingCost_signed_change

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p r theta chi : ℝ}
    (hp : 2 < p) (hr : r ≠ 0) (kernel : SmoothingKernelData p d)
    (hphi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x : Point d) :
    localSmoothingValue kernel chi (fun z ↦ ell (Q z)) x =
      localSmoothingValue kernel chi ell (Q x) := by
  unfold localSmoothingValue
  congr 1
  ext a
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Q v, (smoothingCost_signed_change hp hr kernel hphi ell hsym x v)⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := signedLpLinearMap_surjective hp hsym w
    change Q v = w at hv
    subst w
    exact ⟨v, (smoothingCost_signed_change hp hr kernel hphi ell hsym x v).symm⟩
end V7.Stage5AboveTwoLowerS5A2Envelope
