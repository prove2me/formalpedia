-- Prove2me | solution 2 for Formalism.L2.S.ptEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:46.10807+00:00
-- url     : https://prove2.me/submissions/ccb4242a-9d86-4e2f-808a-5d24c5a7b264

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S
open Formalism.BasicNotions
theorem solution {K : Type*} [Zero K] {i : ℕ} (p : Formalism.MainNotions.S.Point K i) :
    (ptEquiv K i p).1 = ptList p := by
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
  | (try unfold ptEquiv; try unfold ptList; first | rfl | simp_all | ring | omega | grind | aesop)
