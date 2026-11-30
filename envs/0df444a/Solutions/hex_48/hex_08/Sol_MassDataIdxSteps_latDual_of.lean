-- Prove2me | solution 1 for MassDataIdxSteps.latDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:12.691544+00:00
-- url     : https://prove2.me/submissions/a99ae518-d2ac-4c87-9ed7-a0736e60baec

import Mathlib
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
import Definitions.hex_87.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfBack
import Theorems.hex_78.hex_5d.Thm_MassDataIdxSteps_dual_fwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hB : DualBack X p θ) : LatDualP X p θ := by
  first
  | exact fun z => ⟨fun hz => dual_fwd X p θ hθ z hz, hB z⟩
  | exact ⟨fun z hz => dual_fwd X p θ hθ z hz, hB⟩
  | (unfold LatDualP; done)
end MassDataIdxSteps
