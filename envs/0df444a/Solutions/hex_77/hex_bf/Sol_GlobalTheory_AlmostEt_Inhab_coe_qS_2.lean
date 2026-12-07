-- Prove2me | solution 2 for GlobalTheory.AlmostEt.Inhab.coe_qS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:02.482484+00:00
-- url     : https://prove2.me/submissions/f55e5ef6-5c43-4cc3-8743-059e92a389a3

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution (T : Tower p Ω) (n : ℕ) : (qS T n : Ω) = T.qq n := by 
  rfl
