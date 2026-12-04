-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.gRw_NF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:26.860964+00:00
-- url     : https://prove2.me/submissions/5854850e-de2f-4733-b6c0-e867fc496020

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
import Theorems.hex_a8.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_key_alg
import Theorems.hex_13.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_tail
import Theorems.hex_e2.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_frame_memB
import Theorems.hex_77.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_H_one_mem_normal_form_two
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hyp_model
import Theorems.hex_e8.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_frame_memB
import Theorems.hex_e1.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_letter_vec_NF
import Theorems.hex_c0.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_gRw_nil
import Theorems.hex_7f.hex_d7.Thm_Formalism_FourierDecayAlt_P_new_vector_letter_plus
import Theorems.hex_22.hex_3c.Thm_Formalism_YangianSpanCharacter_P_key_alg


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Matrix
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {l : ℕ} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT) (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
include hL hLaw hS hFr
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution : ∀ w : List ℝ, M.CutWord P l (wordP w) → ∀ e, F.gRw P (DQ P) L l w e ∈ NormalFormTwo L (SB L) w.length w.length
  | [], _, e => by rw [gRw_nil hL hLaw hS hFr e]; exact one_mem_normal_form_two (hyp_model hL hLaw)
  | Y :: w, hcw, E => by
    have hcw' := F.cut_tail Y w hcw
    have IH := solution w hcw'
    have hG := F.good_of_cut (Y :: w) hcw
    have hG' := F.good_of_cut w hcw'
    have hNL := Formalism.FourierDecayAlt.P.new_vector_letter_plus (A P (DQ P)) (Fin w.length) P.r L
      (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) ((hFr w hcw').ee_fn _)
    have hE : (ofWord L (startM P (DQ P) l) (wordP w)).ee ((Y : ℝ) : ℂ) ∈ UB L (Fin w.length) :=
      (frame_memB hL hLaw l (wordP w)).1 _
    have hsnoc : Fin.snoc (α := fun _ => Fin 2) (Fin.init E) (E (Fin.last _)) = E := Fin.snoc_init_self E
    rw [← hsnoc, ← F.key_alg hL hS Y w hG hG' (E (Fin.last _)) (Fin.init E)]
    have hcol : (F.abelian₂ L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) *ᵥ
        ![io (L.Ar ((Y : ℝ) : ℂ)), io (L.Br ((Y : ℝ) : ℂ))]) = ![io (L.Di * L.Ahat ((Y : ℝ) : ℂ)),
        io (L.Dbi * L.R0 ((Y : ℝ) : ℂ)) + (ofWord L (startM P (DQ P) l) (wordP w)).ee ((Y : ℝ) : ℂ) *
          io (L.Di * L.Ahat ((Y : ℝ) : ℂ))] := hNL
    rw [hcol]
    have h01 : ∀ c : Fin 2, c ≠ 1 → c = 0 := by decide
    by_cases hc : E (Fin.last w.length) = 1
    · rw [hc]
      exact letter_vec_NF hL hLaw ((Y : ℝ) : ℂ) ((Y : ℝ) : ℂ) _ hE _ IH true (Fin.init E)
    · rw [h01 _ hc]
      exact letter_vec_NF hL hLaw ((Y : ℝ) : ℂ) ((Y : ℝ) : ℂ) _ hE _ IH false (Fin.init E)
end Formalism.FourierDecayAlt.P.MAx3.Z
