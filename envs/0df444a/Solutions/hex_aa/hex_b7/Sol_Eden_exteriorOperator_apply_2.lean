-- Prove2me | solution 2 for Eden.exteriorOperator_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:48.790509+00:00
-- url     : https://prove2.me/submissions/2794921f-5abc-44e3-8c38-2558d42d39dc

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
  rfl
