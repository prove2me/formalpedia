-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.key_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:02:38.274424+00:00
-- url     : https://prove2.me/submissions/0adf48b2-c112-4c39-9e50-e294851f2aba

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
import Theorems.hex_11.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_letters_plus
import Theorems.hex_ac.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_snoc
import Theorems.hex_99.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_F_site_vector_first
import Theorems.hex_5c.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_site_vector_second
import Theorems.hex_1f.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx3_F_uw_cons
import Theorems.hex_db.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mem_Cz
import Theorems.hex_31.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_F_fok_ofWord
import Theorems.hex_b7.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mul_io_apply
import Theorems.hex_2d.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Ar_mem
import Theorems.hex_ad.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Br_mem
import Theorems.hex_e6.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ins_last_apply
import Theorems.hex_77.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_F_F_cons
import Theorems.hex_95.hex_b5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_reorg
import Theorems.hex_72.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd7_mul_io_apply
import Theorems.hex_48.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd8_mul_io_apply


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
variable (P : M.Par) (D : DAlg P.r) (L : LevelData (A P D) P.r) (l : ℕ)
variable {P D L l}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P D L) (hS : SitesOK (K := ℂ) (startM P D l).QQ (sites P D)) (Y : ℝ) (w : List ℝ)
    (hG : Good (wordP (Y :: w))) (hG' : Good (wordP w)) (c : Fin 2) (e : Ix (Fin w.length)) :
    ∑ e', ((abelian₂ L (ofWord L (startM P D l) (wordP w)) ((Y : ℝ) : ℂ) *ᵥ
        ![io (L.Ar ((Y : ℝ) : ℂ)), io (L.Br ((Y : ℝ) : ℂ))]) c) e e' * gRw P D L l w e' =
      gRw P D L l (Y :: w) (Fin.snoc (α := fun _ => Fin 2) e c) := by
  set f := ofWord L (startM P D l) (wordP w) with hf
  set Λ := abelian₂ L f ((Y : ℝ) : ℂ) with hΛ
  set vv : Fin 2 → A P D := ![L.Ar ((Y : ℝ) : ℂ), L.Br ((Y : ℝ) : ℂ)] with hvv
  have hv : ∀ b, v0 (sites P D) ((Y : ℝ) : ℂ) b = vv b := by
    intro b; fin_cases b
    · exact site_vector_first P D L hL _
    · exact site_vector_second P D L hL _
  have hvi : ∀ b, (![io (L.Ar ((Y : ℝ) : ℂ)), io (L.Br ((Y : ℝ) : ℂ))] : Fin 2 → SlopeTestRemainingChoices (Fin w.length) (A P D)) b = io (vv b) := by
    intro b; fin_cases b <;> rfl
  have hvm : ∀ b, vv b ∈ Algebra.adjoin ℂ (sgen P D L) := by
    intro b; fin_cases b
    · exact Ar_mem _
    · exact Br_mem _
  have hfok := fok_ofWord (L := L) (S := Fin w.length) hL l (wordP w) (plusWord_letters_plus w)
  have hcomm : ∀ b e' e'', vv b * f.F e' e'' = f.F e' e'' * vv b := fun b e' e'' =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hvm b) fun y hy =>
      (((mem_Cz P D L).1 (hfok.F e' e'')) y hy).symm).eq.symm

  have hL1 : ∀ e', ((Λ *ᵥ ![io (L.Ar ((Y : ℝ) : ℂ)), io (L.Br ((Y : ℝ) : ℂ))]) c) e e' = ∑ b, Λ c b e e' * vv b := by
    intro e'
    simp only [Matrix.mulVec, dotProduct, hvi, Matrix.sum_apply, mul_io_apply]

  have hF : ∀ e'' b'', (ofWord L (startM P D l) (wordP (Y :: w))).F (Fin.snoc (α := fun _ => Fin 2) e c)
      (Fin.snoc (α := fun _ => Fin 2) e'' b'') = ∑ e', Λ c b'' e e' * f.F e' e'' := by
    intro e'' b''
    rw [F_cons L (startM P D l) Y w, Matrix.mul_apply, sum_snoc]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [ins_last_apply, embM_snoc, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  unfold gRw
  refine Eq.trans ?_ (sum_snoc (N := w.length) (fun E => (ofWord L (startM P D l) (wordP (Y :: w))).F
    (Fin.snoc (α := fun _ => Fin 2) e c) E * uw (sites P D) (wordP (Y :: w)) E)).symm
  have hR : ∀ e'' b'', (ofWord L (startM P D l) (wordP (Y :: w))).F (Fin.snoc (α := fun _ => Fin 2) e c)
      (Fin.snoc (α := fun _ => Fin 2) e'' b'') * uw (sites P D) (wordP (Y :: w)) (Fin.snoc (α := fun _ => Fin 2) e'' b'') =
      (∑ e', Λ c b'' e e' * f.F e' e'') * (vv b'' * uw (sites P D) (wordP w) e'') := by
    intro e'' b''
    rw [hF, uw_cons P D l hS Y w hG hG', Fin.snoc_last, Fin.init_snoc, hv]
  rw [Finset.sum_congr rfl fun e'' _ => Finset.sum_congr rfl fun b'' _ => hR e'' b'']
  rw [Finset.sum_congr rfl fun e' _ => congrArg (· * _) (hL1 e')]
  exact reorg (fun b e' => Λ c b e e') f.F (uw (sites P D) (wordP w)) vv hcomm
end Formalism.FourierDecayAlt.P.MAx3.F
