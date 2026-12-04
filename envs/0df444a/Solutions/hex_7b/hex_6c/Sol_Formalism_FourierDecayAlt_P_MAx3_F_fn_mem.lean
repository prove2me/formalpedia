-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.fn_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:59:04.483754+00:00
-- url     : https://prove2.me/submissions/d257795e-a5e4-4666-b4a6-31ef963005a3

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
import Theorems.hex_c9.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_G_fns_comm
import Theorems.hex_db.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mem_Cz
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_mem_matSub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
variable (P : M.Par) (D : DAlg P.r) (L : LevelData (A P D) P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {x : A P D} (hx : x ∈ L.fns) (hp : ∀ l, L.p l * x = x * L.p l) (hpb : ∀ l, L.pb l * x = x * L.pb l) :
    x ∈ Cz P D L := by
  rw [mem_Cz]
  rintro y (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · exact hp l
  · exact L.fns_comm _ (by simp) _ hx
  · exact L.fns_comm _ (by simp) _ hx
  · exact hpb l
  · exact L.fns_comm _ (by simp) _ hx
  · exact L.fns_comm _ (by simp) _ hx
end Formalism.FourierDecayAlt.P.MAx3.F
