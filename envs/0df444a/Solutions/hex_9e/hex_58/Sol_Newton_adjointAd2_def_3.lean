-- Prove2me | solution 3 for Newton.adjointAd2_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:11.455123+00:00
-- url     : https://prove2.me/submissions/86e3396b-6d6c-49a7-b2bd-a518b9863c7f

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_f2.hex_7d.Def_Newton_Gauge_StructureConstants
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution (A B : SuNAlgebra N) :
    adjointAd2 A B = ⁅A, ⁅A, B⁆⁆ := by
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
  | (try unfold adjointAd2; first | rfl | simp_all | ring | omega | grind | aesop)
