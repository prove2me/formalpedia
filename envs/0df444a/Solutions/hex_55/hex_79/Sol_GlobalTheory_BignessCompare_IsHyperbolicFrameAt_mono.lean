-- Prove2me | solution 1 for GlobalTheory.BignessCompare.IsHyperbolicFrameAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:40.335304+00:00
-- url     : https://prove2.me/submissions/4f3ef68a-3b45-450d-8667-938455a76806

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
import Theorems.hex_2f.hex_1c.Thm_GlobalTheory_BignessCompare_wsmul_add_one
import Theorems.hex_f1.hex_3b.Thm_GlobalTheory_BignessCompare_wadd_assoc
import Theorems.hex_93.hex_3b.Thm_GlobalTheory_BignessCompare_exists_nonZeroComp_mul
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_BignessCompare_nonZeroComp_iff_genNeZero
import Theorems.hex_16.hex_c1.Thm_GlobalTheory_BignessCompare_exists_nonZeroComp
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {ka wL wF : WeightFamilies.Wt D j}
include hj
namespace GlobalTheory.BignessCompare
namespace IsHyperbolicFrameAt
theorem _root_.solution (H : HasForms h j hG wL) {e e' : ℕ} (he : e ≤ e') (hA : IsHyperbolicFrameAt h j hG e wL wF) :
    IsHyperbolicFrameAt h j hG e' wL wF := by
  induction he with
  | refl => exact hA
  | step _ ih =>
    obtain ⟨w', θ, h1, h2⟩ := ih
    obtain ⟨g, hg⟩ := exists_nonZeroComp h j hj hG H
    obtain ⟨θ', h3⟩ := exists_nonZeroComp_mul (XP h j hj) ((nonZeroComp_iff_genNeZero h j hj hG H θ).2 h2) hg
    exact ⟨wadd w' wL, θ', by rw [wadd_assoc, h1, wsmul_add_one], (nonZeroComp_iff_genNeZero h j hj hG H θ').1 h3⟩
end IsHyperbolicFrameAt
end GlobalTheory.BignessCompare
