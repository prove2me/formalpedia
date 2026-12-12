-- Prove2me | solution 1 for SubtractionSolitonCore.soliton_annihilation_zero_residual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:52:55.906978+00:00
-- url     : https://prove2.me/submissions/151aa0cf-caad-4067-942b-c52ed83f4b45

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_0c.hex_ad.Thm_SubtractionSolitonCore_mex3_shadow_invariant

open SubtractionSolitonCore

theorem solution :
    (∀ a b, mex2 a b = 1 → mex3 a b 2 = 1) ∧
    (∀ a b, mex2 a b = 0 → mex3 a b 3 = 0) := by
  constructor
  · intro a b h
    have hne : (2 : Nat) ≠ mex2 a b := by omega
    rw [mex3_shadow_invariant a b 2 hne, h]
  · intro a b h
    have hne : (3 : Nat) ≠ mex2 a b := by omega
    rw [mex3_shadow_invariant a b 3 hne, h]
