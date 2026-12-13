-- Prove2me | solution 2 for GroundTheory.ProfCoh.Supernatural.exp_ofNat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.812989+00:00
-- url     : https://prove2.me/submissions/9d4e6d3d-1a8a-4218-8d7c-06454e70eb97

import Mathlib
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.ProfCoh.Supernatural
theorem solution (n : ℕ) (p : Nat.Primes) : (ofNat n).exp p = n.factorization p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofNat; try unfold exp; try unfold n.factorization; first | rfl | omega | ring | norm_num | simp_all | grind)
