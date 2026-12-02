-- Prove2me | solution 1 for OnlineCRS.Combine.chi_antitone_third
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:50:42.646699+00:00
-- url     : https://prove2.me/submissions/a54fc972-379b-4715-a4cb-6e0e453982be

import Definitions.hex_ed.hex_14.Def_OnlineCRS_Combine_chi
set_option autoImplicit false
open OnlineCRS.Combine

/-- **`χ_e` is non-increasing in its third argument.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, proof of Lemma 2.11, p. 16 (unnumbered): "the first inequality follows since `χ_e` is a
non-increasing function of its third argument (when the other two arguments are fixed)."

If `G' ⊆ G''` then `χ_e(A, G, G'')` implies `χ_e(A, G, G')`. -/
theorem solution {N : Type*} [DecidableEq N] (e : N) (A : Finset N)
    {G G' G'' : Finset (Finset N)} (h : G' ⊆ G'') (hχ : chi e A G G'') : chi e A G G' := by
  intro I hI hG
  exact hχ I hI (h hG)

