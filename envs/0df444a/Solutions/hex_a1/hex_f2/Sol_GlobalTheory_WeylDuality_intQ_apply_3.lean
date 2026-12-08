-- Prove2me | solution 3 for GlobalTheory.WeylDuality.intQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:10.291983+00:00
-- url     : https://prove2.me/submissions/796633f6-7232-42d6-9ecd-14716d2dcb50

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.WeylDuality
theorem solution {r n : ℕ} (F : MvPolynomial (Fin r × Fin n) ℤ) :
    intQ r n F = map (Int.castRingHom ℚ) F := by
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
  | (try unfold intQ; try unfold map; try unfold Int.castRingHom; first | rfl | simp_all | ring | omega | grind | aesop)
