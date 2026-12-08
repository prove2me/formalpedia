-- Prove2me | solution 3 for ULHC.wt_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:41.420814+00:00
-- url     : https://prove2.me/submissions/e45822e8-9d4c-4edc-b481-93fee642fd39

import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
set_option autoImplicit true
open ULHC
open Finset
theorem solution (τ w : StripSpec) (L : List StripSpec) : wt τ (w :: L) = τ.n + wt w L := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
