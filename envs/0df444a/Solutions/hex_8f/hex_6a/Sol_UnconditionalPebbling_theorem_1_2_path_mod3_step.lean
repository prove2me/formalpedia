-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_path_mod3_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:03:09.233964+00:00
-- url     : https://prove2.me/submissions/d90b59ae-f1f1-4b6f-acfb-f05e8a70f8a6

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_7b.hex_66.Thm_UnconditionalPebbling_natSum_weighted_step

open UnconditionalPebbling

theorem solution {k : Nat} {c c' : Config}
    (hs : PebStep (pathGraph k) c c') :
    bipMod3 k c' % 3 = bipMod3 k c % 3 := by
  have hne : hs.u ≠ hs.v := fun h => (pathGraph k).loopless hs.u (h ▸ hs.hadj)
  have hw := natSum_weighted_step hs.hu hs.hv hne c (fun i => if i % 2 = 0 then 1 else 2) hs.hge
  have hceq : bipMod3 k c' =
      natSum k (fun i => (if i % 2 = 0 then 1 else 2) * moveCfg c hs.u hs.v i) := by
    unfold bipMod3
    apply natSum_congr; intro i hi; rw [hs.heq i hi]
  unfold moveCfg at hceq
  rw [← hceq] at hw
  have hpar : hs.u % 2 ≠ hs.v % 2 := by
    have := hs.hadj; unfold pathGraph at this; dsimp only at this; omega
  unfold bipMod3 at hw ⊢
  by_cases hu0 : hs.u % 2 = 0
  · have hv0 : hs.v % 2 ≠ 0 := by omega
    simp only [hu0, hv0, ↓reduceIte] at hw
    omega
  · have hv0 : hs.v % 2 = 0 := by omega
    simp only [hu0, hv0, ↓reduceIte] at hw
    omega
