-- Prove2me | solution 2 for P2M_N4Code_min__proof_irrel_1e0402de89ff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:33.680116+00:00
-- url     : https://prove2.me/submissions/8d81ac22-5a93-4bfa-a85b-cc93651bec1a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution {s : Finset ℕ} (H1 H2 : s.Nonempty) : s.min' H1 = s.min' H2 := by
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
  | (try unfold s.min; first | rfl | omega | ring | norm_num | simp_all | grind)
