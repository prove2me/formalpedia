-- Prove2me | solution 2 for SphereOddDegree.antipodalHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.42607+00:00
-- url     : https://prove2.me/submissions/474fc7be-c3e7-4b3b-8710-ba5b48ccf1a0

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution {n : ℕ} (x : Sphere n) :
    antipodalHomeomorph n x = -x := by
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
  | (try unfold antipodalHomeomorph; first | rfl | simp_all | ring | omega | grind | aesop)
