-- Prove2me | solution 3 for BookProof.MajoranaClifford.Qform_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:19.105158+00:00
-- url     : https://prove2.me/submissions/7366814e-8925-4aec-9c34-84e241a23034

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.Qform_apply
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (v : V) : Qform v = ⟪v, v⟫ := by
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
  | (try unfold Qform; first | rfl | simp_all | ring | omega | grind | aesop)
