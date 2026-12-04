-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.Xw_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:38.122171+00:00
-- url     : https://prove2.me/submissions/6b836b32-9afa-4b0e-94f7-bdedbab2e6a2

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
import Theorems.hex_0d.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_one_act
import Theorems.hex_8e.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_apply_matrix_vector
import Theorems.hex_e2.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_frame_memB
import Theorems.hex_77.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_H_one_mem_normal_form_two
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hyp_model
import Theorems.hex_e8.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_frame_memB
import Theorems.hex_d4.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_apply_matrix_vector
import Theorems.hex_e1.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_letter_vec_NF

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (l : ℕ) (j : M.Ty P → SmQ P.r P.TT) : ∀ w : List ℝ, ∃ 𝒳 : Ix (Fin w.length) → A P (DQ P),
    (∀ e, 𝒳 e ∈ NormalFormTwo L (SB L) w.length w.length) ∧
    ∀ q i, Xw P l L (ju P j) w q i = evQ P (actA P (𝒳 (ixOf P w.length i).1) j (ixOf P w.length i).2) q
  | [] => ⟨fun _ => 1, fun _ => one_mem_normal_form_two (hyp_model hL hLaw), fun q i => by
      show (j i : Qp P.r P.TT → ℂ) q = evQ P (actA P 1 j i) q
      rw [MAx3.one_act]; rfl⟩
  | Y :: w => by
    obtain ⟨𝒳, h1, h2⟩ := solution l j w
    have hE : (frW P l L w).ee (Y : ℂ) ∈ UB L (Fin w.length) := (frame_memB hL hLaw l (wordP w)).1 (Y : ℂ)
    refine ⟨fun e => ∑ e', (if (e (Fin.last w.length) = 1 : Bool) then io (L.Dbi * L.R0 (Y : ℂ)) +
        (frW P l L w).ee (Y : ℂ) * io (L.Di * L.Ahat (Y : ℂ)) else io (L.Di * L.Ahat (Y : ℂ)) :
        SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) (Fin.init e) e' * 𝒳 e', fun e => ?_, fun q bi => ?_⟩
    · exact letter_vec_NF hL hLaw (Y : ℂ) (Y : ℂ) _ hE 𝒳 h1 _ (Fin.init e)
    · obtain ⟨b, i⟩ := bi
      show wordModuleApply P (if b then g2 P l L w Y else g1 P L w Y) (Xw P l L (ju P j) w) q i = _
      rw [apply_matrix_vector P _ 𝒳 j _ h2]
      cases b
      · simp [g1, ixOf]
      · simp [g2, ixOf]
end Formalism.FourierDecayAlt.P.MAx3.I4
