-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.zS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:43:20.056517+00:00
-- url     : https://prove2.me/submissions/aee2406b-3970-4c8e-b538-c9e588065eb6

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
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution (T : Tower p Ω) (n : ℕ) : zS T n ∈ levelAlg T n :=
  Algebra.subset_adjoin (by simp)
end GlobalTheory.AlmostEt.Inhab
