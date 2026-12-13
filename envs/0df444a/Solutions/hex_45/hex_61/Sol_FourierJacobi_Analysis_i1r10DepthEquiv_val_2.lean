-- Prove2me | solution 2 for FourierJacobi.Analysis.i1r10DepthEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.775052+00:00
-- url     : https://prove2.me/submissions/dff58ac1-9318-471b-9fd3-ba4337bd7451

import Mathlib
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
theorem solution (p : I1R10Row × ℕ) :
    (i1r10DepthEquiv p).val = (p.1.val.1,p.1.val.2.1,p.1.val.2.2,p.2) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold i1r10DepthEquiv; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
