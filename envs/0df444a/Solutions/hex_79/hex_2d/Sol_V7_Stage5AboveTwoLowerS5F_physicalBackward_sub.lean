-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalBackward_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:19:43.638141+00:00
-- url     : https://prove2.me/submissions/82c4102c-f293-4b28-8094-5b197cb01931

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open scoped Pointwise
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (x0 : Point d) (R rT : ℝ) (x y : Point d) :
    physicalBackward x0 R rT x - physicalBackward x0 R rT y =
      (rT / R) • (x - y) := by
  unfold physicalBackward
  module
end V7.Stage5AboveTwoLowerS5F
