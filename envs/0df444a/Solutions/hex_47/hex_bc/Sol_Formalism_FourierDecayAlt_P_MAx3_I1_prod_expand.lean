-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.prod_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:46.263152+00:00
-- url     : https://prove2.me/submissions/0abb8192-8e81-4f5c-89ab-8503bfcabe2d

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
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (n : ℕ) (C : ℝ → R) (K : ℕ → R) (hC : ∀ s : ℝ, C s = ∑ k ∈ range (n + 1), ((s : ℂ) ^ k) • K k) :
    ∀ (N : ℕ) (Y : Fin N → ℝ), ((List.ofFn fun a => C (Y a)).reverse).prod =
      ∑ κ : Fin N → Fin (n + 1), mono κ Y • Kp n K κ
  | 0, Y => by simp [Kp, mono]
  | N + 1, Y => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      solution n C K hC N (fun a => Y a.succ), hC (Y 0), Finset.sum_mul_sum]
    have e1 : ∑ κ : Fin (N + 1) → Fin (n + 1), mono κ Y • Kp n K κ =
        ∑ p : Fin (n + 1) × (Fin N → Fin (n + 1)),
          mono (Fin.cons p.1 p.2 : Fin (N + 1) → Fin (n + 1)) Y • Kp n K (Fin.cons p.1 p.2 : Fin (N + 1) → Fin (n + 1)) :=
      ((Fin.consEquiv fun _ => Fin (n + 1)).sum_comp (fun κ => mono κ Y • Kp n K κ)).symm
    rw [e1, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k => (mono κ' fun a => Y a.succ) • Kp n K κ' * (((Y 0 : ℂ) ^ k) • K k)) (n + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mono, Kp, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.reverse_cons,
      List.prod_append, List.prod_singleton]
    rw [smul_mul_smul_comm, mul_comm ((Y 0 : ℂ) ^ (k : ℕ))]
end Formalism.FourierDecayAlt.P.MAx3.I1
