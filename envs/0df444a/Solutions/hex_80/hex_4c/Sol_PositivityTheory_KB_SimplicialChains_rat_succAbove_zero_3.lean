-- Prove2me | solution 3 for PositivityTheory.KB.SimplicialChains.rat_succAbove_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:50.234322+00:00
-- url     : https://prove2.me/submissions/ee72a23d-3188-4837-92f6-c620d08af63b

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
theorem solution {m : ℕ} (x : Fin (m + 2) → G) :
    rat (x ∘ (0 : Fin (m + 2)).succAbove) = fun i => rat x i.succ := by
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
  | (try unfold succAbove; try unfold rat; try unfold i.succ; first | rfl | simp_all | ring | omega | grind | aesop)
