-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.KSuppPf.lg_contAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:10:50.300051+00:00
-- url     : https://prove2.me/submissions/7d30a9b6-48c6-4c45-839a-0e04d04c5b65

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_96.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ContinuousCoords
import Theorems.hex_5e.hex_79.Thm_PositivityTheory_RgBcC_LfSt_KSuppPf_inv_contAt
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.KSuppPf
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt.KSuppPf
theorem _root_.solution (A : Mat n) (hA : A.det ≠ 0) : ContinuousAt lg A := by
  have hi := inv_contAt A hA
  unfold lg
  refine ContinuousAt.log ?_ ?_
  · refine continuousAt_const.add ?_
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    refine ContinuousAt.add (f := fun y : Mat n => ‖y a b‖ ^ 2) (g := fun y : Mat n => ‖y⁻¹ a b‖ ^ 2) ?_ ?_
    · exact ((continuous_norm.comp ((continuous_apply b).comp (continuous_apply a))).continuousAt).pow 2
    · exact (continuous_norm.continuousAt.comp
        (((continuous_apply b).comp (continuous_apply a)).continuousAt.comp hi)).pow 2
  · have : 0 ≤ ∑ a, ∑ b, (‖A a b‖ ^ 2 + ‖A⁻¹ a b‖ ^ 2) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
    positivity
end PositivityTheory.RgBcC.LfSt.KSuppPf
