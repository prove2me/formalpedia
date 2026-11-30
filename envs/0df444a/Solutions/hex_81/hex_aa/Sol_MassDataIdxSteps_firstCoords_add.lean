-- Prove2me | solution 1 for MassDataIdxSteps.firstCoords_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:24.634236+00:00
-- url     : https://prove2.me/submissions/90251611-bdce-48ad-bf2e-f54b31aa041e

import Definitions.hex_20.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstCoordsMulVec
import Definitions.hex_58.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsTensorSmul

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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (a b : Fin X.B.I.n → TpX X p) : crd1 X p θ Q (a + b) = crd1 X p θ Q a + crd1 X p θ Q b := by
  unfold crd1
  rw [map_add, show (pr1 θ a + pr1 θ b) ∘ (idxEquiv X).symm =
    pr1 θ a ∘ (idxEquiv X).symm + pr1 θ b ∘ (idxEquiv X).symm from rfl, Matrix.mulVec_add]
end MassDataIdxSteps
