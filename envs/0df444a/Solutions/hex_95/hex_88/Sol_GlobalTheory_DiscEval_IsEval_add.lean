-- Prove2me | solution 1 for GlobalTheory.DiscEval.IsEval.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:06:00.163842+00:00
-- url     : https://prove2.me/submissions/d0cce4d9-5925-4de3-8484-535d0dac6a90

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_DiscEval_Tends_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
namespace IsEval
theorem _root_.solution {L L' : PowerSeries K} {x y y' : B} (h : IsEval p i κ L x y) (h' : IsEval p i κ L' x y') :
    IsEval p i κ (L + L') x (y + y') := by
  have := Tends.add h h'
  intro r
  simpa only [psum, map_add, add_mul, sum_add_distrib] using this r
end IsEval
end GlobalTheory.DiscEval
