-- Prove2me | solution 1 for MassDataIdxSteps.secondSplitCoord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:28.706976+00:00
-- url     : https://prove2.me/submissions/327fba58-ed17-4d46-a53a-57e7a12e2582

import Mathlib
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant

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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (c : FpX X p) (t : TpX X p) : th2 X p θ (c • t) = c * th2 X p θ t := by
  show (θ (c • t)).2 = c * (θ t).2
  rw [map_smul]
  rfl
end MassDataIdxSteps
