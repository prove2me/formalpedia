-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.colFac_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:31.440436+00:00
-- url     : https://prove2.me/submissions/8dd118a0-16b0-4a60-bf39-260bf3b9ae06

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Theorems.hex_e6.hex_96.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_det_wh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ)
namespace Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
theorem _root_.solution (I : X.ColCh j) (v : X.Pl) (s : Fin (X.G.P.n' v)) (b : BX X) (c : ℕ) :
    IsWeightedHomogeneous (wB X j v s) (X.colFac j I b.1 b.2 c)
      (X.colHt b.1 (j + 1) b.2 c * if b = ⟨v, s⟩ then 1 else 0) := by
  unfold Sys.colFac
  refine det_wh _ _ _ fun i i' => ?_
  rw [Matrix.of_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun a _ => ?_
  exact (isWeightedHomogeneous_X _ (wB X j v s) (⟨b.1, (b.2, a, I b.1 b.2 c i'.val)⟩ : X.ZA j)).C_mul _
end Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
