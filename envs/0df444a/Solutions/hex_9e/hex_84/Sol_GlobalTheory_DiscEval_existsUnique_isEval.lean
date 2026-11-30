-- Prove2me | solution 1 for GlobalTheory.DiscEval.existsUnique_isEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:10:35.544934+00:00
-- url     : https://prove2.me/submissions/cc663bab-c4f2-4bfa-a508-755243abd289

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_40.hex_5d.Thm_GlobalTheory_DiscEval_Tends_unique
import Theorems.hex_7c.hex_3f.Thm_GlobalTheory_DiscEval_exists_isEval_rate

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
theorem _root_.solution [IsAdicComplete (Ideal.span {(p : C)}) C] (hi : Function.Injective i)
    (hp : IsUnit (p : B)) (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L) {x : C}
    (hx : ∃ M : ℕ, (p : C) ∣ x ^ M) : ∃! y : B, IsEval p i κ L (i x) y :=
  (exists_isEval_rate hp h hL hx).elim fun y hy => ⟨y, hy.1, fun _ h' => Tends.unique hi h' hy.1⟩
end GlobalTheory.DiscEval
