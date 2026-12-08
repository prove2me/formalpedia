-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_rest
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:44.998761+00:00
-- url     : https://prove2.me/submissions/33f71748-9d38-4834-85ee-f3f82678fbae

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)
theorem solution (i j : Fin M) : hypOne A i.succ.succ j.succ.succ = A i j := by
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
  | (try unfold i.succ.succ; try unfold j.succ.succ; first | rfl | omega | ring | norm_num | simp_all | grind)
