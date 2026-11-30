-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.mk_le_of_denseRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:42.020319+00:00
-- url     : https://prove2.me/submissions/1b51d6fb-7ac9-4848-8ef8-890177772c78

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Theorems.hex_23.hex_25.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_tendsto_of_choice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution {X Y : Type} [MetricSpace X] {f : Y → X} (hf : DenseRange f) :
    #X ≤ #(ℕ → Y) := by
  have h : ∀ x : X, ∀ k : ℕ, ∃ y, dist x (f y) < 1 / ((k : ℝ) + 1) := fun x k =>
    Metric.denseRange_iff.mp hf x _ (by positivity)
  choose u hu using h
  refine Cardinal.mk_le_of_injective (f := u) ?_
  intro x x' hxx'
  have hx := tendsto_of_choice f x (u x) (hu x)
  have hx' := tendsto_of_choice f x' (u x') (hu x')
  rw [hxx'] at hx
  exact tendsto_nhds_unique hx hx'
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
