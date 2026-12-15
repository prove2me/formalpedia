-- Prove2me | solution 1 for TCS500.Atlas.TCS0002
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:08:50.997903+00:00
-- url     : https://prove2.me/submissions/afee9c60-f812-4f24-b8e0-61ea55178136
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker
import Theorems.hex_e5.hex_f0.Thm_TCS500_Atlas_blocked_refutation_checker_correct
import Theorems.hex_a2.hex_43.Thm_TCS500_Atlas_blocked_refutation_checker_polytime
import Theorems.hex_28.hex_13.Thm_TCS500_Atlas_blocked_refutations_polynomially_bounded

open AtlasA AtlasCNFRefutation

theorem solution : AtlasA.TCS0002 := by
  obtain ⟨c,k,short⟩ := TCS500.Atlas.blocked_refutations_polynomially_bounded
  refine ⟨fun x => acceptBytes x = true,c,k,TCS500.Atlas.blocked_refutation_checker_polytime,?_,?_⟩
  · intro x hx
    obtain ⟨F,T,eq,ok⟩ := (TCS500.Atlas.blocked_refutation_checker_correct.1 x).mp hx
    exact ⟨F,cnfBytes T,eq,(TCS500.Atlas.blocked_refutation_checker_correct.2.2.2 F).mp ⟨T,ok⟩⟩
  · intro F hF
    obtain ⟨T,hlen,ok⟩ := short F hF
    exact ⟨cnfBytes T,hlen,(TCS500.Atlas.blocked_refutation_checker_correct.2.1 F T).trans ok⟩
