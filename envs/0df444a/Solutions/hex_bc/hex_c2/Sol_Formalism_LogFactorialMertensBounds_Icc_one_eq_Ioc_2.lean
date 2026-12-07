-- Prove2me | solution 2 for Formalism.LogFactorialMertensBounds.Icc_one_eq_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:24.964567+00:00
-- url     : https://prove2.me/submissions/23a3266d-38cc-4ac1-94d9-b5db0177272e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
