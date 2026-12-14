-- Prove2me | solution 2 for SphereOddDegree.antipodalHomeomorph_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:38.245591+00:00
-- url     : https://prove2.me/submissions/18b7213a-7ddb-46f9-bca0-218dd0825f3f

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution (n : ℕ) :
    (antipodalHomeomorph n).symm = antipodalHomeomorph n := by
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
  | (try unfold antipodalHomeomorph; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
