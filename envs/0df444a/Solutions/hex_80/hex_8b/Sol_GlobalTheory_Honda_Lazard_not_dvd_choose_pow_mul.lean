-- Prove2me | solution 1 for GlobalTheory.Honda.Lazard.not_dvd_choose_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:40:46.84102+00:00
-- url     : https://prove2.me/submissions/a47109c3-8b51-41f2-93d0-3f35f7b7a91c

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.Lazard
namespace GlobalTheory.Honda.Lazard
theorem _root_.solution {l : ℕ} (hp : l.Prime) (m : ℕ) (hm : ¬ l ∣ m) :
    ∀ v : ℕ, ¬ l ∣ (l ^ v * m).choose (l ^ v) := by
  haveI := Fact.mk hp
  intro v
  induction v with
  | zero => simpa using hm
  | succ v ih =>
    have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (l ^ (v + 1) * m) (l ^ (v + 1)) l _
    have e1 : l ^ (v + 1) * m = l * (l ^ v * m) := by ring
    have e2 : l ^ (v + 1) = l * l ^ v := by ring
    rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_div_cancel_left _ hp.pos, Nat.choose_zero_right, one_mul] at h
    rw [e1, e2]
    intro hd
    exact ih ((Nat.modEq_zero_iff_dvd.1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hd))))
end GlobalTheory.Honda.Lazard
