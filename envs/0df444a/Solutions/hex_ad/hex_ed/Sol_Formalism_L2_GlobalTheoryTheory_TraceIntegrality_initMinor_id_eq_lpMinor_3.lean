-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.initMinor_id_eq_lpMinor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:15.836209+00:00
-- url     : https://prove2.me/submissions/e0ce4f0f-c05c-4bda-9e57-c53f4ac57b6a

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
theorem solution (R : Type) [CommRing R] (m : ℕ) :
    initMinor R (r := m) (n := m) (s := m) id le_rfl = lpMinor R (r := m) (n := m) m le_rfl le_rfl := by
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
  | (try unfold le_rfl; first | rfl | omega | ring | norm_num | simp_all | grind)
