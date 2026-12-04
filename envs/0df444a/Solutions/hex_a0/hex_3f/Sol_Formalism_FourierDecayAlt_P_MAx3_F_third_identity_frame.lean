-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.third_identity_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:25:50.751455+00:00
-- url     : https://prove2.me/submissions/1f83e5b5-a840-403b-bce1-16b684ea6f1d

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
import Theorems.hex_8e.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_apply_matrix_vector
import Theorems.hex_13.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_tail
import Theorems.hex_09.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Xw_eq
import Theorems.hex_36.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx3_F_third_identity_frame_sum
import Theorems.hex_90.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx3_F_matvec_assoc
import Theorems.hex_2c.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_F_DnM_diag
import Theorems.hex_54.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_F_part_sum
import Theorems.hex_81.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx3_F_part_eigen
import Theorems.hex_d6.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_F_part_U
import Theorems.hex_e6.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_part_alt_alt
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_c_diagonal
import Theorems.hex_0b.hex_79.Thm_Formalism_FourierDecayAlt_P_frame_module_of_word
import Theorems.hex_7f.hex_d7.Thm_Formalism_FourierDecayAlt_P_new_vector_letter_plus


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
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hTT : 0 ≤ P.TT) (hOK : P.OK) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (hL : IsModelLevel P (DQ P) L)
    (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
    (hFC : ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)), M.CutWord P l w →
      FrameConcl P (DQ P) l L w)
    (j : M.Ty P → SmQ P.r P.TT) (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (hE : JEigen P j lam)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) (ω : Qp P.r P.TT) (i : Iota P w.length) :
    gstL P l L w Y (fun ω k => ((dwW P l (Y :: w) ω k : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) ω k) ω i =
      ((((-1 : ℝ) ^ (P.k - l) * ∏ s, (Y + lam s)) * dwW P l w ω i : ℝ) : ℂ) * Xw P l L (ju P j) w ω i := by
  have hcw' := cut_tail Y w hcw
  have hX := Xw_eq hL hS (fun w h => (hFC _ _ h).1) j w hcw'
  have hFr : IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)) := (hFC _ _ hcw').1
  have hCD := Formalism.FourierDecayAlt.P.c_diagonal (A P (DQ P)) (Fin w.length) P.r L (startM P (DQ P) l) (M.Ty P) (kap P (DQ P))
    (M.x0 P l) (fun Y => rfl) (fun Y => rfl) (wordP w)
  have hq : (ofWord L (startM P (DQ P) l) (wordP w)).q = qw (startM P (DQ P) l).q (wordP w) :=
    (Formalism.FourierDecayAlt.P.frame_module_of_word (A P (DQ P)) (Fin w.length) P.r L (startM P (DQ P) l) (wordP w)).2.2.1
  have hNLP := Formalism.FourierDecayAlt.P.new_vector_letter_plus (A P (DQ P)) (Fin w.length) P.r L
    (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) (hFr.ee_fn _)
  have hg1 : g1 P L w Y = gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0 := (congrFun hNLP 0).symm
  have hg2 : g2 P l L w Y = gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1 := (congrFun hNLP 1).symm
  have hDn := DnM_diag (l := l) hL Y w hCD.2.2 hCD.1 hCD.2.1 hq
  have h0 : ∀ (i' : Iota P w.length) (q : Qp P.r P.TT),
      ((dwW P l (Y :: w) q (false, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q (false, i') =
      evQ P (actA P (∑ e1, (DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) 0 0 *
        gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0) (ixOf P w.length i').1 e1 *
        gRw P (DQ P) L l w e1) j (ixOf P w.length i').2) q :=
    fun i' q => part_U hTT hOK hl1 hlk j Y w hcw hX hg1 hg2 hDn 0 false rfl i' q
  have h1 : ∀ (i' : Iota P w.length) (q : Qp P.r P.TT),
      ((dwW P l (Y :: w) q (true, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q (true, i') =
      evQ P (actA P (∑ e1, (DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) 1 1 *
        gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1) (ixOf P w.length i').1 e1 *
        gRw P (DQ P) L l w e1) j (ixOf P w.length i').2) q :=
    fun i' q => part_U hTT hOK hl1 hlk j Y w hcw hX hg1 hg2 hDn 1 true rfl i' q
  have e0 := apply_matrix_vector P (star (gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0))
    (fun e' => ∑ e1, (DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) 0 0 *
        gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0) e' e1 * gRw P (DQ P) L l w e1) j
    (fun q' i' => ((dwW P l (Y :: w) q' (false, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q' (false, i'))
    h0 ω i
  have e1 := apply_matrix_vector P (star (gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1))
    (fun e' => ∑ e1, (DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) 1 1 *
        gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1) e' e1 * gRw P (DQ P) L l w e1) j
    (fun q' i' => ((dwW P l (Y :: w) q' (true, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q' (true, i'))
    h1 ω i
  have hsplit : gstL P l L w Y (fun ω k => ((dwW P l (Y :: w) ω k : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) ω k) ω i =
      wordModuleApply P (star (gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0))
        (fun q' i' => ((dwW P l (Y :: w) q' (false, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q' (false, i')) ω i +
      wordModuleApply P (star (gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1))
        (fun q' i' => ((dwW P l (Y :: w) q' (true, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q' (true, i')) ω i := by
    unfold gstL
    rw [hg1, hg2]
  rw [hsplit, e0, e1, part_sum]
  have hKF := (matvec_assoc (Kop L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ))
    (ofWord L (startM P (DQ P) l) (wordP w)).F (uw (sites P (DQ P)) (wordP w)) (ixOf P w.length i).1).trans
    (third_identity_frame_sum hL hOK hS hFC Y w hcw (ixOf P w.length i).1)
  rw [show ∑ e1, Kop L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) (ixOf P w.length i).1 e1 *
      gRw P (DQ P) L l w e1 = _ from hKF]
  rw [part_eigen j lam hE, part_alt_alt hTT hOK hl1 hlk hL j w hcw' hCD.2.2, ← hX]
  show _ = ((((-1 : ℝ) ^ (P.k - l) * ∏ s, (Y + lam s)) * (Wq P ω ^ w.length *
    (cs (M.x0 P l (ixOf P w.length i).2) (M.qC P) (wordP w) (ixOf P w.length i).1).re) : ℝ) : ℂ) * _
  unfold M.sgn
  push_cast
  ring
end Formalism.FourierDecayAlt.P.MAx3.F
