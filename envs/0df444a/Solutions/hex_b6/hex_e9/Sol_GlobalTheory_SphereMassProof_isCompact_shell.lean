-- Prove2me | solution 1 for GlobalTheory.SphereMassProof.isCompact_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:26.390791+00:00
-- url     : https://prove2.me/submissions/ced0049a-e5de-49f0-b66d-6d44ece05653

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProof
import Theorems.hex_ed.hex_08.Thm_GlobalTheory_SphereMassProof_qf_pos_eq
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_RealPlaceCompare_continuous_qf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.SphereMassProof
namespace GlobalTheory.SphereMassProof
theorem _root_.solution (M : ℕ) : IsCompact {x : Sp M 0 | qf x ∈ Set.Icc (1 / 2 : ℝ) 2} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage GlobalTheory.RealPlaceCompare.continuous_qf) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Sp M 0)) (r := 2)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have h1 : ‖x i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : qf x ≤ 2 := hx.2
  rw [qf_pos_eq] at h2
  nlinarith [norm_nonneg (x i)]
end GlobalTheory.SphereMassProof
