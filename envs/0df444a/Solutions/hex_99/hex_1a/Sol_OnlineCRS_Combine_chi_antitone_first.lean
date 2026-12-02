-- Prove2me | solution 1 for OnlineCRS.Combine.chi_antitone_first
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:52:17.579778+00:00
-- url     : https://prove2.me/submissions/96ec5c50-2d27-4dca-b46a-dc2a97a0b1b8


import Mathlib
import Definitions.hex_ed.hex_14.Def_OnlineCRS_Combine_chi
set_option autoImplicit false
open OnlineCRS.Combine

/-- **`χ_e` is non-increasing in its first argument.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, proof of Lemma 2.11, p. 16 (unnumbered): "Next, observe that `χ_e` is also non-increasing in
its first argument (when the other two arguments are fixed)."

If `A ⊆ A'` then `χ_e(A', G, G')` implies `χ_e(A, G, G')`. -/
theorem solution {N : Type*} [DecidableEq N] (e : N) {A A' : Finset N}
    {G G' : Finset (Finset N)} (h : A ⊆ A') (hχ : chi e A' G G') : chi e A G G' := by
  intro I hIA hIG
  exact hχ I (Finset.Subset.trans hIA h) hIG

