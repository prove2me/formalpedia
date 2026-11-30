-- Prove2me | solution 1 for GlobalTheory.DiscEval.exists_pos_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:25.173883+00:00
-- url     : https://prove2.me/submissions/e21f5557-b92b-49ad-9254-e8526034c165

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval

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
theorem _root_.solution {x : C} (hx : ∃ M : ℕ, (p : C) ∣ x ^ M) : ∃ M : ℕ, 0 < M ∧ (p : C) ∣ x ^ M :=
  hx.elim fun M hM => ⟨M + 1, M.succ_pos, hM.trans (pow_dvd_pow _ M.le_succ)⟩
end GlobalTheory.DiscEval
