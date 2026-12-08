-- Prove2me | solution 3 for Eden.exteriorOperator_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:24.123531+00:00
-- url     : https://prove2.me/submissions/1f4cb7c2-71d2-4ae9-b18c-619e5b641fd8

import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
import Definitions.hex_50.hex_86.Def_Eden_SelectedProducts
import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_b7.hex_c3.Def_Eden_ExteriorOperatorNorm
set_option autoImplicit true
noncomputable section
open Set
open Eden
theorem solution (k : ℕ) (A : PhaseSpace →ₗ[ℝ] PhaseSpace)
    (v : ExteriorSpace k) : exteriorOperator k A v = exteriorPower.map k A v := by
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
  | (try unfold exteriorOperator; try unfold exteriorPower.map; first | rfl | simp_all | ring | omega | grind | aesop)
