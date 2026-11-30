-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.certified_agree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:11.031369+00:00
-- url     : https://prove2.me/submissions/0fc3a96b-58f1-4ff8-a7fb-e86f3c306c32

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified
import Theorems.hex_79.hex_5e.Thm_RecoveryStorage3SUM_Certified_claim_5_1

set_option autoImplicit false

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified in
theorem solution {A : Finset ℤ} {K L K' L' : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (run' : Attempt A K' L') (inv : Fin K → Fin L → ℕ → Option ℕ)
    (inv' : Fin K' → Fin L' → ℕ → Option ℕ) (cap cap' : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hp' : 0 < run'.p)
    (h : Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c)
    (h' : Certified A B run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c)
    (A' B' : Finset ℤ) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
      zValue A' B' run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c := by
  rw [(claim_5_1 B R run inv cap c hp).2.2 h A' B' hA hB,
    (claim_5_1 B R run' inv' cap' c hp').2.2 h' A' B' hA hB]
