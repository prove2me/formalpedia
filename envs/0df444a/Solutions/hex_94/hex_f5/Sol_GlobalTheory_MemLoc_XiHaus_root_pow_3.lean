-- Prove2me | solution 3 for GlobalTheory.MemLoc.XiHaus.root_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:49:48.792138+00:00
-- url     : https://prove2.me/submissions/1829f57c-a6f3-4533-be80-41c6c3e6abed

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.XiHaus
variable {l : ℕ} [Fact l.Prime]
theorem solution (e : Per.Fl l) : ((frobeniusEquiv (Per.Fl l) l).symm e) ^ l = e := by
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
  | (try unfold frobeniusEquiv; try unfold Per.Fl; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
