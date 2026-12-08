-- Prove2me | solution 3 for Formalism.LogFactorialMertensBounds.Icc_one_eq_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:43.008415+00:00
-- url     : https://prove2.me/submissions/f4a9467b-ef6e-42ee-bd82-6125f1db3ea7

import Definitions.hex_54.hex_7b.Def_Formalism_StatementU
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ArithmeticFunction
noncomputable section
open Formalism
open Formalism.LogFactorialMertensBounds
theorem solution (k : ℕ) : Finset.Icc 1 k = Finset.Ioc 0 k := by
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
  | (try unfold Finset.Icc; try unfold Finset.Ioc; first | rfl | omega | ring | norm_num | simp_all | grind)
