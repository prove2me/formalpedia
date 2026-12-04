-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.residues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:14:09.056181+00:00
-- url     : https://prove2.me/submissions/619d7ef3-faee-4040-8a34-2bad5f1e9917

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
import Theorems.hex_8b.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_frame_difference
import Theorems.hex_7b.hex_06.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ctx_of
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_ee_at
import Theorems.hex_20.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_weights_nonneg
import Theorems.hex_37.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_ss_bound
import Theorems.hex_6c.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_let_bound
import Theorems.hex_0d.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_norm_sub_sq_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
set_option maxHeartbeats 800000
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ResiduesQ := by
  refine ⟨Real.sqrt (176 * Real.exp 7 + 2 * Real.exp 14), Real.sqrt_nonneg _, ?_⟩
  intro P l L j lam α β Lb c Ntot hH w hw hl Y s hY hYs (ω : Qp P.r P.TT) (v : Iota P w.length → ℂ)
  rw [Real.sq_sqrt (by positivity)]
  have h := ctx_of P l L j lam α β Lb c Ntot hH w hw hl Y s hY hYs
  have hL : IsModelLevel P (DQ P) L := hH.1.2.2.2.1
  have hee1 := h.ee_at L hL Y h.hYm (fun p hp => (h.hfar p hp).1)
  have hee2 := h.ee_at L hL (Y + s) h.hYsm (fun p hp => (h.hfar p hp).2)
  have hdec : ∀ i i' : Iota P w.length,
      ptMat P ((frW P l L w).ee (Y : ℂ)) ω i i' - ptMat P ((frW P l L w).ee ((Y + s : ℝ) : ℂ)) ω i i' =
        dSS P w Y (Y + s) ω (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2 (ixOf P w.length i').2 -
        dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2 (ixOf P w.length i').2 := by
    intro i i'
    rw [hee1, hee2, ← evalOne_frame_difference P w L hL Y (Y + s) ω]
    rfl
  show ∑ i, dwW P l (Y :: w) ω (true, i) *
      ‖∑ i', (ptMat P ((frW P l L w).ee (Y : ℂ)) ω i i' - ptMat P ((frW P l L w).ee ((Y + s : ℝ) : ℂ)) ω i i') * v i'‖ ^ 2 ≤
    (176 * Real.exp 7 + 2 * Real.exp 14) * ∑ i, dwW P l (Y :: w) ω (false, i) * ‖v i‖ ^ 2
  simp_rw [hdec, sub_mul, sum_sub_distrib]
  have hS := h.ss_bound ω v
  have hLb := h.let_bound ω v
  calc ∑ i, dwW P l (Y :: w) ω (true, i) *
        ‖∑ i', dSS P w Y (Y + s) ω (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i' -
          ∑ i', dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i'‖ ^ 2
      ≤ ∑ i, dwW P l (Y :: w) ω (true, i) *
          (2 * ‖∑ i', dSS P w Y (Y + s) ω (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i'‖ ^ 2 +
          2 * ‖∑ i', dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i'‖ ^ 2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_sub_sq_le _ _) (h.weights_nonneg ω i).1
    _ = 2 * ∑ i, dwW P l (Y :: w) ω (true, i) *
          ‖∑ i', dSS P w Y (Y + s) ω (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i'‖ ^ 2 +
        2 * ∑ i, dwW P l (Y :: w) ω (true, i) *
          ‖∑ i', dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1 (ixOf P w.length i).2
            (ixOf P w.length i').2 * v i'‖ ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 2 * (88 * Real.exp 7 * ∑ i', dwW P l (Y :: w) ω (false, i') * ‖v i'‖ ^ 2) +
        2 * (Real.exp 14 * ∑ i', dwW P l (Y :: w) ω (false, i') * ‖v i'‖ ^ 2) := by
        gcongr
    _ = (176 * Real.exp 7 + 2 * Real.exp 14) * ∑ i, dwW P l (Y :: w) ω (false, i) * ‖v i‖ ^ 2 := by ring
end Formalism.FourierDecayAlt.P.MAx3.R
