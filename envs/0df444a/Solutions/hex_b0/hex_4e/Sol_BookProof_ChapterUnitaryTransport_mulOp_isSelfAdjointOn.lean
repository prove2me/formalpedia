-- Prove2me | solution 1 for BookProof.ChapterUnitaryTransport.mulOp_isSelfAdjointOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-19T05:45:50.318336+00:00
-- url     : https://prove2.me/submissions/5fcf317f-bdd0-4a55-b58a-8ba21cecaed3

-- Generated from ChapterUnitaryTransport.lean — solution of BookProof.ChapterUnitaryTransport.mulOp_isSelfAdjointOn
import Mathlib
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Theorems.hex_67.hex_d4.Thm_BookProof_ChapterUnitaryTransport_adjointDomain_mulOp
import Theorems.hex_57.hex_72.Thm_BookProof_ChapterUnboundedPosition_adjointDomain_eq_mulDomain
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterUnitaryTransport



open scoped InnerProductSpace
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterF7
open BookProof.ChapterUnboundedPosition


variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

set_option maxHeartbeats 1000000 in

theorem solution (f : ℤ → ℝ) : IsSelfAdjointOn (mulDomain f) (mulOp f) := by
  rw [IsSelfAdjointOn, adjointDomain_mulOp]
  exact adjointDomain_eq_mulDomain f
