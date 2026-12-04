-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.ee_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:39.424493+00:00
-- url     : https://prove2.me/submissions/861051d5-2bc7-44b2-8b56-574972b9f286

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
import Theorems.hex_8d.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_plusWord_letters_plus
import Theorems.hex_73.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_eeA_split
import Theorems.hex_bd.hex_46.Thm_Formalism_FourierDecayAlt_P_admissible_joint_alt
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_dc.hex_a8.Thm_Formalism_FourierDecayAlt_P_cut_admissible
import Theorems.hex_dc.hex_23.Thm_Formalism_FourierDecayAlt_P_ee_conjugation
import Theorems.hex_27.hex_47.Thm_Formalism_FourierDecayAlt_P_fr_residue_form
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_aa.hex_91.Thm_Formalism_FourierDecayAlt_P_interlacing_sign
import Theorems.hex_10.hex_02.Thm_Formalism_FourierDecayAlt_P_level_star_holds
import Theorems.hex_d2.hex_a7.Thm_Formalism_FourierDecayAlt_P_q_positive_interlacing
import Theorems.hex_d4.hex_ca.Thm_Formalism_FourierDecayAlt_P_q_positive_shift
import Theorems.hex_3d.hex_b8.Thm_Formalism_FourierDecayAlt_P_realPoints_statement
import Theorems.hex_87.hex_23.Thm_Formalism_FourierDecayAlt_P_start_admissible
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_types_interlace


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (l : ℕ) (L : R.LevelData (A P (DQ P)) P.r) (hOK : P.OK) (hl1 : 1 ≤ l) (hlk : l ≤ P.k)
    (hL : IsModelLevel P (DQ P) L) (w : List ℝ) (hcutW : M.CutWord P l (wordP w))
    (hpts : ∀ a ∈ wordP w, ∀ j, a.pt ≠ gJ P j) (Y : ℂ) (hinv : Y ∈ (ofWord L (startM P (DQ P) l) (wordP w)).inv)
    (hinv1 : Y + 1 ∈ (ofWord L (startM P (DQ P) l) (wordP w)).inv) (hne : ∀ j, Y ≠ gJ P j) :
    (frW P l L w).ee Y = Kw L (wordP w) +
      (∑ j, (Y - gJ P j)⁻¹ • (io (L.ζ * L.ζbi * ZJ P j) * mult (wordP w) (gJ P j))) - letterSum [] (wordP w) Y := by
  have hTT : 0 ≤ P.TT := (mul_pos hOK.T_pos hOK.T'_pos).le
  have hLaws : (DQ P).Laws P.TT := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTT
  have hStar : IsStarLevel L := Formalism.FourierDecayAlt.P.level_star_holds P (DQ P) hLaws L hL
  have hStart : IsLevelStart L (startM P (DQ P) l) := Formalism.FourierDecayAlt.P.start_admissible P hOK (DQ P) hLaws l L hL
  have hAdm : admitted (startM P (DQ P) l) (wordP w) :=
    (Formalism.FourierDecayAlt.P.admissible_joint_alt P (DQ P) l _ (wordP w)).2
      (Formalism.FourierDecayAlt.P.cut_admissible Formalism.FourierDecayAlt.P.interlacing_sign Formalism.FourierDecayAlt.P.q_positive_interlacing
        Formalism.FourierDecayAlt.P.q_positive_shift Formalism.FourierDecayAlt.P.types_interlace Formalism.FourierDecayAlt.P.realPoints_statement
        P hOK l hl1 hlk _ (wordP w) hcutW)
  have hee : ∀ Y, (startM P (DQ P) l).ee Y = L.ζ * L.ζbi * ∑ j, (Y - gJ P j)⁻¹ • ZJ P j := by
    intro Y
    obtain ⟨_, _, _, _, _, _, hz, _, _, hzbi, _⟩ := hL
    rw [hz, hzbi]
    show eeA P (DQ P) Y = _
    unfold eeA
    rw [eeA_split]
    rfl
  exact Formalism.FourierDecayAlt.P.fr_residue_form Formalism.FourierDecayAlt.P.frame_of_admissible_word Formalism.FourierDecayAlt.P.ee_conjugation (A P (DQ P))
    (Fin w.length) P.r L (startM P (DQ P) l) (Fin (P.k - 1) × M.Ty P) (ZJ P) (gJ P) (wordP w) hStar hStart hAdm
    (plusWord_letters_plus w) hee hpts Y hinv hinv1 hne
end Formalism.FourierDecayAlt.P.MAx3.R
