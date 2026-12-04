-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.factor_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:41.539213+00:00
-- url     : https://prove2.me/submissions/da9bedee-c6b5-4317-a238-6baa2fd2ea29

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_cb.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_meas
import Theorems.hex_a3.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_mem
import Theorems.hex_8b.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bm_mem
import Theorems.hex_9b.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_BB_le
import Theorems.hex_45.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bi_mem
import Theorems.hex_b7.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monPoly
import Theorems.hex_35.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ptMat_bdd
import Theorems.hex_ab.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cont_of_mem
import Theorems.hex_d1.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ptMat_cont
import Theorems.hex_dd.hex_dd.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_factor_id
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_inv_prop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx3.NF
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.FactorExistsQ := by
  intro P l L j lam α β Lb Ntot hH N hN
  have hOK : P.OK := hH.1.1
  have hL : IsModelLevel P (DQ P) L := hH.1.2.2.2.1
  have hTT : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hu : ∀ π, (fun q => ju P j q π) ∈ smSub P.r P.TT := fun π => (j π).2
  obtain ⟨c, hcm, hc⟩ := monPoly P L (ju P j) hu N
  refine ⟨(fun y q i => monL P L (ju P j) 0 (List.ofFn y) q (cast (iota_len P N y) i),
    fun Y q i k => ptMat P (Bm P l L (List.ofFn Y)) q (cast (iota_len P N Y) i) (cast (iota_len P N Y) k)),
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact MAx3.Wq_meas P
  · intro y i
    exact (cont_of_mem P (monL_mem P L (ju P j) hu 0 (List.ofFn y) _)).measurable
  · intro Y i k
    exact (ptMat_cont P _ _ _).measurable
  · intro Y hY s ω i
    exact factor_id hTT hL (ju P j) hu N Y s ω i
  · intro Y hY
    have hB := Bm_mem (l := l) hTT.le hL (List.ofFn Y)
    have hBi := Bi_mem (l := l) hTT.le hL (List.ofFn Y)
    obtain ⟨C1, hC1⟩ := ptMat_bdd P (Bm P l L (List.ofFn Y)) fun e e' => BB_le hTT hL (hB e e')
    obtain ⟨C2, hC2⟩ := ptMat_bdd P (Bi P l L (List.ofFn Y)) fun e e' => BB_le hTT hL (hBi e e')
    refine ⟨max C1 C2, fun ω i k => ptMat P (Bi P l L (List.ofFn Y)) ω (cast (iota_len P N Y) i) (cast (iota_len P N Y) k),
      fun ω i k => ⟨(hC1 _ _ _).trans (le_max_left _ _), (hC2 _ _ _).trans (le_max_right _ _)⟩,
      fun i k => (ptMat_cont P _ _ _).measurable, fun ω v i => ?_⟩
    exact inv_prop hTT hL (List.ofFn Y) N (iota_len P N Y) ω v i
  · exact ⟨c, fun y ω i => hc y ω i⟩
end Formalism.FourierDecayAlt.P
