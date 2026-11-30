-- Prove2me | solution 1 for MassDataIdxSteps.firstCoords_tensor_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:41:19.924757+00:00
-- url     : https://prove2.me/submissions/c936a35d-f2fd-4ec5-a9da-a8a475ac8b5d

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
    crd1 X p θ Q (t • v) = (θ t).1 • crd1 X p θ Q v := by
  unfold crd1
  have : pr1 θ (t • v : Fin X.B.I.n → TpX X p) ∘ (idxEquiv X).symm = (θ t).1 • (pr1 θ v ∘ (idxEquiv X).symm) := by
    funext i
    show (θ (t * v ((idxEquiv X).symm i))).1 = (θ t).1 * (θ (v ((idxEquiv X).symm i))).1
    rw [map_mul]; rfl
  rw [this, Matrix.mulVec_smul]
end MassDataIdxSteps
