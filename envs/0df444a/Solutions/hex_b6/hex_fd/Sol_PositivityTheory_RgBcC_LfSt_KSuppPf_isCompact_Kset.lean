-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.KSuppPf.isCompact_Kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:53:07.900201+00:00
-- url     : https://prove2.me/submissions/eae3af24-ca7d-42a1-a1f2-be3d683693a1

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_96.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ContinuousCoords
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
theorem _root_.solution (B : ℝ) : IsCompact (Kset n B) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.inter
    · exact isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const
    · refine isClosed_le (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_) continuous_const
      exact ((continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp continuous_fst))).pow 2).add
        ((continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp continuous_snd))).pow 2)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|B| + 1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hent : ∀ a b, ‖p.1 a b‖ ≤ |B| + 1 ∧ ‖p.2 a b‖ ≤ |B| + 1 := by
      intro a b
      have hle : ‖p.1 a b‖ ^ 2 + ‖p.2 a b‖ ^ 2 ≤ B := by
        refine le_trans ?_ hp.2
        refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖p.1 a b‖ ^ 2 + ‖p.2 a b‖ ^ 2))
          (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a))
        exact Finset.single_le_sum (f := fun b => ‖p.1 a b‖ ^ 2 + ‖p.2 a b‖ ^ 2)
          (fun b _ => by positivity) (Finset.mem_univ b)
      have h1 : ‖p.1 a b‖ ^ 2 ≤ |B| := le_trans (by nlinarith [sq_nonneg ‖p.2 a b‖]) (le_abs_self B)
      have h2 : ‖p.2 a b‖ ^ 2 ≤ |B| := le_trans (by nlinarith [sq_nonneg ‖p.1 a b‖]) (le_abs_self B)
      constructor
      · nlinarith [norm_nonneg (p.1 a b), abs_nonneg B, sq_nonneg (‖p.1 a b‖ - 1)]
      · nlinarith [norm_nonneg (p.2 a b), abs_nonneg B, sq_nonneg (‖p.2 a b‖ - 1)]
    have hB : 0 ≤ |B| + 1 := by positivity
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(Matrix.norm_le_iff hB).2 fun a b => (hent a b).1, (Matrix.norm_le_iff hB).2 fun a b => (hent a b).2⟩
end PositivityTheory.RgBcC.LfSt.KSuppPf
