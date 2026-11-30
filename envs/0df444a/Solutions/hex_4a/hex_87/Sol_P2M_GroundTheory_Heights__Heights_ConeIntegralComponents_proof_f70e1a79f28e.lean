-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_proof_f70e1a79f28e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:36:15.768964+00:00
-- url     : https://prove2.me/submissions/15724085-db45-4370-9a3b-2e0b8b78a470

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
import Theorems.hex_a2.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_coneBall_subset_4de864f7fc5d
import Theorems.hex_ad.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_hausdorffMeasure_zero_f06309d68909
import Theorems.hex_5e.hex_95.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870
import Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
import Theorems.hex_c5.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
import Theorems.hex_df.hex_27.Thm_P2M_GroundTheory_Heights__Heights_measurableSet_coneBall_4b3833b98430
import Theorems.hex_bd.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_mem_minimalPrimes_of_mem_fundCycle_support_ac08cec74a0f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open ConeIntegralComponents
namespace GroundTheory.Heights₂.Heights
namespace ConeIntegralComponents
theorem _root_.solution (hEx : ChowFormExists.Statement)
    (hBC : ChowFormBaseChange.Statement) (hDim : ConeDimOfChowForm.Statement)
    (hInt : ConeFsLogIntegrable.Statement) (hMeet : ConeMeetNull.Statement) :
    ConeIntegralComponents.Statement := by
  intro n e h P u hP hu
  classical
  set S := (fundCycle (complexFibreIdeal P)).support with hS
  set μ := Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ) (X := EuclideanSpace ℂ (Fin n)) with hμ
  obtain ⟨g, hg⟩ := exists_chowForm_components hEx hBC hP
  have hdimW : ∀ W ∈ S, ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ W) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) :=
    fun W hW => (hDim ℂ n (e + 1) W (g W) (hg W hW).1 (hg W hW).2).le
  have hJW : ∀ W ∈ S, complexFibreIdeal P ≤ W :=
    fun W hW => (mem_minimalPrimes_of_mem_fundCycle_support hW).1.2
  have hae : coneBall h (complexFibreIdeal P) =ᵐ[μ] ⋃ W ∈ S, coneBall h W := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) (hausdorffMeasure_zero e), ?_⟩
    · rcases coneBall_subset h (complexFibreIdeal_isRadical hP) hy.1 with h0 | h1
      · exact h0
      · exact absurd h1 hy.2
    · have hsub : (⋃ W ∈ S, coneBall h W) ⊆ coneBall h (complexFibreIdeal P) :=
        Set.iUnion₂_subset fun W hW y (hy : y ∈ coneBall h W) =>
          (⟨hy.1, fun q hq => hy.2 q (hJW W hW hq)⟩ : y ∈ coneBall h (complexFibreIdeal P))
      rw [Set.sdiff_eq_empty.2 hsub, measure_empty]
  have key := setIntegral_finset_biUnion_ae (μ := μ) (f := fun y => fsLog h u (h.pointOf y)) S
    (fun W _ => measurableSet_coneBall h W)
    (fun W hW W' hW' hne => hMeet n e h W W' (hg W hW).1.isPrime (hg W' hW').1.isPrime hne
      (hdimW W hW) (hdimW W' hW'))
    (fun W hW => hInt n e h W (g W) u (hg W hW).1 (hg W hW).2 (hu W hW))
  unfold coneIntegral
  rw [← Finset.sum_div]
  congr 1
  change ∑ W ∈ S, ∫ y in coneBall h W, fsLog h u (h.pointOf y) ∂μ =
    ∫ y in coneBall h (complexFibreIdeal P), fsLog h u (h.pointOf y) ∂μ
  rw [setIntegral_congr_set hae, key]
end ConeIntegralComponents
end GroundTheory.Heights₂.Heights
