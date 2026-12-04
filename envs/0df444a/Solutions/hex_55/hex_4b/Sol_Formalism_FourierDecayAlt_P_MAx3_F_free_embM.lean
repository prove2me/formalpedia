-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.free_embM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:36:13.437532+00:00
-- url     : https://prove2.me/submissions/8e46f2b5-7943-4665-ab21-617085609c59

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
import Theorems.hex_ac.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_snoc
import Theorems.hex_8e.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_F_eU_mul_snoc
import Theorems.hex_02.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mul_eU_snoc
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
variable {A : Type} [Ring A] {N : ℕ}
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {X : SlopeTestRemainingChoices (Fin (N + 1)) A} (hX : FreeOf (Fin.last N) X) : X = embM (resM X) := by
  have key : ∀ e e' b b', X (sn e b) (sn e' b') = if b = b' then X (sn e 0) (sn e' 0) else 0 := by
    intro e e' b b'
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl]
      have := congrFun (congrFun (hX b 0).eq (sn e b)) (sn e' 0)
      rw [eU_mul_snoc, mul_eU_snoc, if_pos rfl, if_pos rfl] at this
      exact this.symm
    · rw [if_neg h]
      have := congrFun (congrFun (hX b b).eq (sn e b)) (sn e' b')
      rw [eU_mul_snoc, mul_eU_snoc, if_pos rfl, if_neg (Ne.symm h)] at this
      exact this
  ext E E'
  rw [← Fin.snoc_init_self (α := fun _ => Fin 2) E, ← Fin.snoc_init_self (α := fun _ => Fin 2) E', key, embM_snoc]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.F
