-- Prove2me | solution 1 for ThreeSum.GlobalEncoding.dvd_sub_rawHash_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:13:19.164198+00:00
-- url     : https://prove2.me/submissions/4cbc09f8-c7c1-4492-9bb4-44ae5dbd00ed

import Definitions.hex_2d.hex_78.Def_Submission_ThreeSum_LocalHashMoments
import Definitions.hex_3a.hex_6d.Def_Submission_ThreeSum_Radix
import Mathlib.Data.List.OfFn
import Definitions.hex_a7.hex_c9.Def_Submission_ThreeSum_GlobalEncoding
import Theorems.hex_bc.hex_09.Thm_ThreeSum_GlobalEncoding_rawHash_cast

set_option autoImplicit false
open ThreeSum ThreeSum.GlobalEncoding
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open LocalGraph LocalCoverBounds LocalHashMoments
namespace ThreeSum.GlobalEncoding
theorem _root_.solution {h L : ℕ} (a : ℤ)
    (w : Weight L (LocalField h)) (s : Fin L → Bool) :
    (localPrime h : ℤ) ∣ a - rawHash w s ↔
      HashFamily.hashValue w s = (a : LocalField h) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, rawHash_cast, sub_eq_zero]
  exact eq_comm
end ThreeSum.GlobalEncoding
