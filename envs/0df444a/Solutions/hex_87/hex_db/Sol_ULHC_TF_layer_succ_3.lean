-- Prove2me | solution 3 for ULHC.TF.layer_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:39.829573+00:00
-- url     : https://prove2.me/submissions/87bed073-31d9-4774-8cd1-0e106473443a

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF
theorem solution (V : Finset Pt) (F : Finset Edge) (k : ℕ) :
    layer V F (k + 1) = layer V F k ∪ (layer V F k).biUnion (nbr V F) := by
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
  | (try unfold layer; try unfold biUnion; try unfold nbr; first | rfl | omega | ring | norm_num | simp_all | grind)
