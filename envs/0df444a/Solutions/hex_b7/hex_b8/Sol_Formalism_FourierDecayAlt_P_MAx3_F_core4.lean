-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.core4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:49.887148+00:00
-- url     : https://prove2.me/submissions/0b21230c-30a8-445c-ad5d-0ed324890130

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
import Theorems.hex_f5.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_F_good_of_cut
import Theorems.hex_ac.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_snoc
import Theorems.hex_af.hex_21.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_sum
import Theorems.hex_3f.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_io
import Theorems.hex_99.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_F_site_vector_first
import Theorems.hex_5c.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_site_vector_second
import Theorems.hex_13.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_tail
import Theorems.hex_55.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_embM
import Theorems.hex_07.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_lift_tail
import Theorems.hex_6e.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_F_good_of_cutW
import Theorems.hex_dd.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_F_liftL_plus
import Theorems.hex_65.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_F_reg_new
import Theorems.hex_99.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_TT_free
import Theorems.hex_8a.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx3_F_uw_lift
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_8e.hex_10.Thm_Formalism_FourierDecayAlt_P_model_words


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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P (DQ P) L) (hOK : P.OK) (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) (e : Ix (Fin w.length)) :
    ∑ e', CwR L l Y w e e' * uw (sites P (DQ P)) (wordP w) e' =
      uw (sites P (DQ P)) (wordP w) e * C0 (startM P (DQ P) l).QQ (sites P (DQ P)) ((Y : ℝ) : ℂ) := by
  have hTT : 0 ≤ P.TT := (mul_pos hOK.T_pos hOK.T'_pos).le
  have hcwl := cut_lift_tail Y w hcw
  have hGl : Good ((wordP w).map liftL) := good_of_cutW _ (liftL_plus w) hcwl
  have hG : Good (wordP w) := good_of_cut w (cut_tail Y w hcw)
  have hMW := (Formalism.FourierDecayAlt.P.model_words P hOK (DQ P) (Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTT) l
    (Fin (w.length + 1)) ((wordP w).map liftL) hGl).2 ((Y : ℝ) : ℂ) (reg_new Y w hcw) (Complex.conj_ofReal _) (sn e 0)

  have hTTf := TT_free (P := P) (l := l) L Y w
  have hCw : Cw (startM P (DQ P) l).QQ (sites P (DQ P)) ((wordP w).map liftL) ((Y : ℝ) : ℂ) = embM (CwR L l Y w) := by
    unfold Cw CwR
    rw [embM_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [embM_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [embM_mul, embM_mul, embM_io, embM_io]
    have hv : ∀ c, v0 (sites P (DQ P)) ((Y : ℝ) : ℂ) c = (![L.Ar ((Y : ℝ) : ℂ), L.Br ((Y : ℝ) : ℂ)] : Fin 2 → A P (DQ P)) c := by
      intro c; fin_cases c
      · exact site_vector_first P (DQ P) L hL _
      · exact site_vector_second P (DQ P) L hL _
    exact congr (congrArg (· * ·) (congrArg₂ (· * ·)
      (congrArg (fun x => (io (star x) : SlopeTestRemainingChoices (Fin (w.length + 1)) (A P (DQ P)))) (hv k)) (free_embM (hTTf k k'))))
      (congrArg (fun x => (io x : SlopeTestRemainingChoices (Fin (w.length + 1)) (A P (DQ P)))) (hv k'))
  rw [hCw, uw_lift hS w hG hGl e 0, if_pos rfl, sum_snoc] at hMW
  simp only [embM_snoc, uw_lift hS w hG hGl, ite_mul, zero_mul] at hMW
  rw [← hMW]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg (Ne.symm hb)]) (by simp), if_pos rfl, if_pos rfl]
end Formalism.FourierDecayAlt.P.MAx3.F
