-- Prove2me | solution 1 for LrsStructureRecovery.T02_skew_norm_frob_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:13:46.098045+00:00
-- url     : https://prove2.me/submissions/12f3651c-40b2-40b2-9770-f4472ec29d67

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Theorems.hex_ef.hex_8d.Thm_LrsStructureRecovery_T01_skew_norm_cocycle

open LrsStructureRecovery

theorem solution (f : Int → Int)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (a : Int) (i : Nat) :
    a * f (skewNorm f a i) = skewNorm f a (i + 1) := by
  have h1 := T01_skew_norm_cocycle f hmul hone a 1 i
  have h1i : 1 + i = i + 1 := by omega
  rw [h1i] at h1
  have hn1 : skewNorm f a 1 = a := by simp [skewNorm, iterFrob]
  have hf1 : iterFrob f 1 (skewNorm f a i) = f (skewNorm f a i) := rfl
  rw [hn1, hf1] at h1
  exact h1.symm
