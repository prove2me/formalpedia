-- Prove2me | solution 3 for GlobalTheory.UnipotentFibration.pair_smul_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:26.050579+00:00
-- url     : https://prove2.me/submissions/61def6f6-b7df-478e-89b6-63b476ea9d95

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
theorem solution (g : pairGroup P N hnorm) (z : N × G) :
    ((g • z).1 : G) = (g.1.1 : G) * z.1.1 * (g.1.2 : G)⁻¹ := by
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
