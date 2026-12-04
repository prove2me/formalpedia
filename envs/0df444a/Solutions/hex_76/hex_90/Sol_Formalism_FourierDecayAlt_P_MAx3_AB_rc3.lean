-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.rc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:03:12.153157+00:00
-- url     : https://prove2.me/submissions/937add8a-9f69-45e8-80ab-4f7143200f49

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
import Theorems.hex_c4.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_pow
import Theorems.hex_01.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_BA_memZ
import Theorems.hex_bc.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_BA_comm_fnP
import Theorems.hex_34.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_rc1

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {N : ℕ} {ψ : ℝ → ℝ} (hψ : admitted ψ) {x : A P (DQ P)} (hx : x ∈ NFD L N) (Y : ℂ) {E : A P (DQ P)}
    (hE : E ∈ Formalism.FourierDecayAlt.P.MAx3.I4.BA L) :
    G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1) * (E * (L.Di * L.Ahat Y) * (Ph P ψ * x)) ∈ Z P L (N + 1) := by
  obtain ⟨hD', hDi, hDb, hDbi, hG, hW⟩ := fnPs hTTp hL hLaw
  have hc : E * (G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1)) = (G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1)) * E :=
    BA_comm_fnP hTTp hL hLaw hE (isFnP_mul (isFnP_pow hG (N + 1)) (isFnP_pow hDb (N + 1)))
  have e : G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1) * (E * (L.Di * L.Ahat Y) * (Ph P ψ * x)) =
      E * (G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1) * (L.Di * L.Ahat Y * (Ph P ψ * x))) := by
    calc G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1) * (E * (L.Di * L.Ahat Y) * (Ph P ψ * x))
        = (G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1)) * E * (L.Di * L.Ahat Y * (Ph P ψ * x)) := by simp only [mul_assoc]
      _ = E * (G.Gs P (-1) ^ (N + 1) * L.Db ^ (N + 1)) * (L.Di * L.Ahat Y * (Ph P ψ * x)) := by rw [hc]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  exact BA_memZ hTTp hL hLaw hE (rc1 hTTp hL hLaw hψ hx Y)
end Formalism.FourierDecayAlt.P.MAx3.AB
