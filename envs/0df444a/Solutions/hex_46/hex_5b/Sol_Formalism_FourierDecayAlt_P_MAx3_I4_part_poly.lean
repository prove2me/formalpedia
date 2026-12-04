-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.part_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:18.064819+00:00
-- url     : https://prove2.me/submissions/236b7ff6-7237-4742-b47a-54b29a1bb960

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
import Theorems.hex_41.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_smul
import Theorems.hex_94.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_sum
import Theorems.hex_c7.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx3_G_io_smul
import Theorems.hex_10.hex_e0.Thm_Formalism_FourierDecayAlt_P_Fr11_io_smul
import Theorems.hex_e9.hex_ca.Thm_Formalism_FourierDecayAlt_P_Fr6_io_smul
import Theorems.hex_82.hex_b4.Thm_Formalism_FourierDecayAlt_P_Fr9_io_smul
import Theorems.hex_93.hex_6a.Thm_Formalism_FourierDecayAlt_P_Wd2_io_smul
import Theorems.hex_4f.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd6_io_smul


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {N : ℕ} (x : ℂ → A P (DQ P)) (d : ℕ) (hx : G.PolyIn (fun s => x (0 + s)) d)
    (U : Qp P.r P.TT → Iota P N → ℂ) : ∃ α : Fin (d + 1) → Qp P.r P.TT → Iota P N → ℂ,
    ∀ Y q i, wordModuleApply P (io (x Y)) U q i = ∑ k : Fin (d + 1), Y ^ (k : ℕ) * α k q i := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨fun k q i => wordModuleApply P (io (a k)) U q i, fun Y q i => ?_⟩
  have e1 : x Y = ∑ k ∈ Finset.range (d + 1), Y ^ k • a k := by
    have := ha Y; simp only [zero_add] at this; exact this
  have e2 : (io (x Y) : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) = ∑ k ∈ Finset.range (d + 1), Y ^ k • io (a k) := by
    rw [e1]
    unfold io
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := G.io_smul P (S := Fin N) (Y ^ k) (a k)
    unfold io at this
    exact this
  rw [e2, G.apply_matrix_sum]
  simp only [G.apply_matrix_smul]
  rw [Finset.sum_range (fun k => Y ^ k * wordModuleApply P (io (a k)) U q i)]
end Formalism.FourierDecayAlt.P.MAx3.I4
