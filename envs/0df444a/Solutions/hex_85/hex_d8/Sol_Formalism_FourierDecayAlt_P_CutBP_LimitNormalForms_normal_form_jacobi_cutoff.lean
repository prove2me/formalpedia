-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.normal_form_jacobi_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:08.436076+00:00
-- url     : https://prove2.me/submissions/db377ba8-d5a1-4aa4-a507-e542e7feb2f7

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_72.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFJCutFF
import Theorems.hex_62.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_jf_mem_ffkb
import Theorems.hex_8e.hex_44.Thm_Formalism_FourierDecayAlt_P_CutBP_cutN_ckOn
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_3c.hex_8d.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_cutN_supp
import Theorems.hex_7d.hex_15.Thm_Formalism_FourierDecayAlt_P_JFxG_cptInCC_G
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution : NFJCutFF := by
  intro Wp Wq _ _ _ _ _ _ P p f hf n
  apply jf_mem_ffkb
  have hcomp : IsCompact {g : B.Mat P.k P.r | B.gN g ≤ 2 * ((n : ℝ) + 1)} := by
    have hcont : Continuous (fun g : B.Mat P.k P.r => B.gN g) := by
      unfold B.gN
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ =>
          Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i)))
    have hsub : {g : B.Mat P.k P.r | B.gN g ≤ 2 * ((n : ℝ) + 1)}
        ⊆ Metric.closedBall (0 : B.Mat P.k P.r) (2 * ((n : ℝ) + 1)) := by
      intro g hg
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => le_trans ?_ hg
      unfold B.gN
      rw [← Real.sqrt_sq (norm_nonneg (g i j))]
      apply Real.sqrt_le_sqrt
      rw [← Complex.normSq_eq_norm_sq]
      calc Complex.normSq (g i j) ≤ ∑ j', Complex.normSq (g i j') :=
            Finset.single_le_sum (f := fun j' => Complex.normSq (g i j'))
              (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', Complex.normSq (g i' j') :=
            Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (g i' j'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_le hcont continuous_const) hsub
  intro A m
  refine Formalism.FourierDecayAlt.P.JFxG.cptInCC_G (Formalism.FourierDecayAlt.P.CutBP.cutN_ckOn hf n) hcomp ?_ A m
  intro g hg hgC
  by_contra hne
  exact hgC (Formalism.FourierDecayAlt.P.FormNormSumIdentities.cutN_supp f n g hg hne)
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
