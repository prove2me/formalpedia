-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.sep_of_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:35:04.149423+00:00
-- url     : https://prove2.me/submissions/c0d8eea7-8468-47fc-b217-638ed7e87541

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
import Theorems.hex_dd.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_R_rho_le
import Theorems.hex_90.hex_79.Thm_Formalism_FourierDecayAlt_P_rho_raise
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (hOK : P.OK) (πs πt : M.Ty P) (m : ℕ) (hm : m ∈ Icc 1 (P.k - 1))
    (hup : M.Up P m πs πt) : ∀ j ∈ Icc 1 (P.k - 1), 1 ≤ |(-M.rho P πs m - 1) - -M.rho P πs j| := by
  intro j hj
  have hrho := Formalism.FourierDecayAlt.P.rho_raise P m πs πt hup
  have hs := Formalism.FourierDecayAlt.P.types_interlace P hOK πs
  have ht := Formalism.FourierDecayAlt.P.types_interlace P hOK πt
  have hm' := mem_Icc.1 hm
  have hj' := mem_Icc.1 hj
  rcases lt_trichotomy j m with hlt | heq | hgt
  · have h1 := rho_le P.k P.u P.u' (M.rho P πt) ht j m hj'.1 hlt.le hm'.2
    rw [hrho j hj, if_neg (ne_of_lt hlt), hrho m hm, if_pos rfl] at h1
    have : (1 : ℝ) ≤ ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - j)
    rw [abs_of_pos (by linarith)]; linarith
  · subst heq
    rw [show -M.rho P πs j - 1 - -M.rho P πs j = -1 by ring]; simp
  · have h1 := rho_le P.k P.u P.u' (M.rho P πs) hs m j hm'.1 hgt.le hj'.2
    have : (1 : ℝ) ≤ ((j - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - m)
    rw [abs_of_neg (by linarith)]; linarith
end Formalism.FourierDecayAlt.P.MAx3.R
