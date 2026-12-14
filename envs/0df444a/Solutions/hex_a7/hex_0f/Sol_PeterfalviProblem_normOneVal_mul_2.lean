-- Prove2me | solution 2 for PeterfalviProblem.normOneVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:48.265242+00:00
-- url     : https://prove2.me/submissions/cb9aed33-11f0-4875-af0b-bd18d14fb5bf

import Mathlib
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
theorem solution (u v : normOneUnits p q) :
    normOneVal (u * v) = normOneVal u * normOneVal v := by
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
  | (try unfold normOneVal; first | rfl | ring | abel | norm_num | simp_all | grind)
