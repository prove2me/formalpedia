-- Prove2me | solution 1 for MassDataIdxSteps.secondCoords_tensor_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:09.738138+00:00
-- url     : https://prove2.me/submissions/e538b182-ccb7-409c-b7ff-65290a3a22ce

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
theorem _root_.solution (t : TpX X p) (v : Fin X.B.I.n → TpX X p) :
    crd2 X p θ Q (t • v) = (θ t).2 • crd2 X p θ Q v := by
  unfold crd2
  have : pr2 θ (t • v : Fin X.B.I.n → TpX X p) ∘ (idxEquiv X).symm = (θ t).2 • (pr2 θ v ∘ (idxEquiv X).symm) := by
    funext i
    show (θ (t * v ((idxEquiv X).symm i))).2 = (θ t).2 * (θ (v ((idxEquiv X).symm i))).2
    rw [map_mul]; rfl
  rw [this, Matrix.mulVec_smul, Matrix.mulVec_smul]
end MassDataIdxSteps
