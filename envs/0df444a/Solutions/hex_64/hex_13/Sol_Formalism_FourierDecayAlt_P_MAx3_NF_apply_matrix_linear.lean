-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.apply_matrix_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:50.065386+00:00
-- url     : https://prove2.me/submissions/8cc0bd9f-54b2-41bb-87b8-d8932d123dde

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
import Theorems.hex_a7.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx3_G_toSm_of_mem
import Theorems.hex_76.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_def
import Theorems.hex_b2.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_op_sum_smul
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution {N : ℕ} {ι : Type} (s : Finset ι) (b : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (a : ι → ℂ)
    (V : ι → Qp P.r P.TT → Iota P N → ℂ) (hV : ∀ t i, (fun q => V t q i) ∈ smSub P.r P.TT)
    (q : Qp P.r P.TT) (i : Iota P N) :
    wordModuleApply P b (fun q' i' => ∑ t ∈ s, a t * V t q' i') q i = ∑ t ∈ s, a t * wordModuleApply P b (V t) q i := by
  have hts : ∀ k, toSm P (fun q' => ∑ t ∈ s, a t * V t q' k) = ∑ t ∈ s, a t • toSm P (fun q' => V t q' k) := by
    intro k
    have hf : (fun q' => ∑ t ∈ s, a t * V t q' k) = ∑ t ∈ s, a t • (fun q' => V t q' k) := by
      funext q'; simp
    have hmem : (fun q' => ∑ t ∈ s, a t * V t q' k) ∈ smSub P.r P.TT := by
      rw [hf]; exact Subalgebra.sum_mem _ fun t _ => Subalgebra.smul_mem _ (hV t k) _
    rw [G.toSm_of_mem P hmem]
    apply Subtype.ext
    funext q'
    simp [G.toSm_of_mem P (hV _ k)]
  calc wordModuleApply P b (fun q' i' => ∑ t ∈ s, a t * V t q' i') q i
      = ∑ e', ∑ π', ∑ t ∈ s, a t * evQ P (((b (ixOf P N i).1 e') (ixOf P N i).2 π').1
          (toSm P fun q' => V t q' (iotaOf P N e' π'))) q := by
        rw [G.apply_matrix_def]
        refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun π' _ => ?_
        rw [hts]
        generalize ((b (ixOf P N i).1 e') (ixOf P N i).2 π').1 = T
        exact op_sum_smul P s T (fun t => toSm P (fun q' => V t q' (iotaOf P N e' π'))) a q
    _ = ∑ e', ∑ t ∈ s, ∑ π', a t * evQ P (((b (ixOf P N i).1 e') (ixOf P N i).2 π').1
          (toSm P fun q' => V t q' (iotaOf P N e' π'))) q := Finset.sum_congr rfl fun e' _ => Finset.sum_comm
    _ = ∑ t ∈ s, ∑ e', ∑ π', a t * evQ P (((b (ixOf P N i).1 e') (ixOf P N i).2 π').1
          (toSm P fun q' => V t q' (iotaOf P N e' π'))) q := Finset.sum_comm
    _ = ∑ t ∈ s, a t * wordModuleApply P b (V t) q i := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [G.apply_matrix_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [Finset.mul_sum]
end Formalism.FourierDecayAlt.P.MAx3.NF
