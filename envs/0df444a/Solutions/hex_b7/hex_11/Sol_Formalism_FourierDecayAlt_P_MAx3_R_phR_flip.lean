-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.phR_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:35:55.361151+00:00
-- url     : https://prove2.me/submissions/7593d53d-32cd-42df-bba7-b40ec4b79d48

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
import Theorems.hex_b9.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_cons
import Theorems.hex_27.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_congr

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (la : Letter ℂ S) (e e' : Ix S) (he : ∀ x, x ≠ la.intersection_update_fsHerm_neg_one → e x = e' x) (hea : e la.intersection_update_fsHerm_neg_one = 0)
    (he'a : e' la.intersection_update_fsHerm_neg_one ≠ 0) (Z : ℝ) : ∀ (v : List (Letter ℂ S)), (v.map Letter.intersection_update_fsHerm_neg_one).Nodup → la ∈ v →
    phR v e Z = phR v e' Z * ((Z - la.pt.re) / (Z - la.pt.re - 1))
  | [], _, h => absurd h List.not_mem_nil
  | b :: v, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [phR_cons, phR_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · have hv : ∀ c ∈ v, e c.intersection_update_fsHerm_neg_one = e' c.intersection_update_fsHerm_neg_one := fun c hc => he _ (fun e0 => hnd.1 (e0 ▸ List.mem_map_of_mem hc))
      rw [phR_congr v e e' hv, if_pos hea, if_neg he'a]; ring
    · have hb : b.intersection_update_fsHerm_neg_one ≠ la.intersection_update_fsHerm_neg_one := fun e0 => hnd.1 (e0 ▸ List.mem_map_of_mem h')
      rw [he _ hb, solution la e e' he hea he'a Z v hnd.2 h']; ring
end Formalism.FourierDecayAlt.P.MAx3.R
