-- Prove2me | solution 3 for ULHC.endCell_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:17.978632+00:00
-- url     : https://prove2.me/submissions/2149f882-a5c0-42a8-8d07-02dab67d1bfc

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
set_option autoImplicit true
open ULHC
open Finset
theorem solution (c : Pt) (s : Side) (k : ℕ) : endCell ⟨c, s, k + 2⟩ = cellJ c s (k + 1) := by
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
  | (try unfold endCell; try unfold cellJ; first | rfl | omega | ring | norm_num | simp_all | grind)
