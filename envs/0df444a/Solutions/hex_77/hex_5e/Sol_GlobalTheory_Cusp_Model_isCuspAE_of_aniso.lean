-- Prove2me | solution 1 for GlobalTheory.Cusp.Model.isCuspAE_of_aniso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:29:39.498487+00:00
-- url     : https://prove2.me/submissions/b2b2b78e-4756-4ca1-b6d2-966ed7557739

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_9d.hex_8f.Thm_GlobalTheory_Cusp_exists_proper_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]
omit [μ.IsHaarMeasure]
namespace GlobalTheory.Cusp.Model
theorem _root_.solution (h : wittIndex V = 0) (F : DividedPowerChartLift V μ) : IsCuspAE V μ F := fun 𝔉 h' =>
  absurd (exists_proper_iff.1 ⟨𝔉, h'⟩) (by omega)
end GlobalTheory.Cusp.Model
