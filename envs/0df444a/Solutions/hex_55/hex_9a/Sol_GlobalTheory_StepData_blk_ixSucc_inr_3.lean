-- Prove2me | solution 3 for GlobalTheory.StepData.blk_ixSucc_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:26:31.681535+00:00
-- url     : https://prove2.me/submissions/1017f264-36e2-42dd-99a9-5ff66274ee73

import Mathlib
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.StepData ValuativeRel Matrix
open GlobalTheory GlobalTheory.StepData
open GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : Type} [Fintype r] [DecidableEq r] [Fintype t] [DecidableEq t]
omit [Fintype r] [DecidableEq r] [Fintype t] [DecidableEq t]
theorem solution {j : ℕ} (s : t) : (ixSucc r t j (.inr s)).blk = j + 1 := by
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
  | (try unfold ixSucc; try unfold inr; try unfold blk; first | rfl | omega | ring | norm_num | simp_all | grind)
