-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.group_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:13.427698+00:00
-- url     : https://prove2.me/submissions/03524f25-b362-482d-b073-1e5976be01e2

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
import Theorems.hex_d2.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx3_G_ev_Gpow
import Theorems.hex_8d.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_L_Phiq_rpow
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (K : ℕ) (a b : ℕ → SmQ P.r P.TT)
    (h : ∀ s : ℝ, ∑ k ∈ Finset.range (K + 1), Phi P (fun x : ℝ => x ^ s) k * a k =
      ∑ k ∈ Finset.range (K + 1), Phi P (fun x : ℝ => x ^ s) k * b k) :
    ∀ k ∈ Finset.range (K + 1), a k = b k := by
  intro k hk
  apply Subtype.ext; funext x

  let pa : Polynomial ℂ := ∑ k ∈ Finset.range (K + 1), Polynomial.C (evQ P (a k) x) * Polynomial.X ^ k
  let pb : Polynomial ℂ := ∑ k ∈ Finset.range (K + 1), Polynomial.C (evQ P (b k) x) * Polynomial.X ^ k
  have hev : ∀ s : ℝ, pa.eval (s : ℂ) = pb.eval (s : ℂ) := by
    intro s
    have hs := congrArg (fun f : SmQ P.r P.TT => evQ P f x) (h s)
    simp only [MAx2.Jet.evQ_sum, MAx2.Jet.evQ_mul, Phiq_rpow, G.evQ_smul, G.ev_Gpow] at hs
    have hG : ((Gq P x ^ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (Gq_pos P x) s).ne'
    simp only [pa, pb, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have e1 : ∀ (c : ℕ → SmQ P.r P.TT), ∑ k ∈ Finset.range (K + 1), (s : ℂ) ^ k * ((Gq P x ^ s : ℝ) : ℂ) * evQ P (c k) x =
        ((Gq P x ^ s : ℝ) : ℂ) * ∑ k ∈ Finset.range (K + 1), evQ P (c k) x * (s : ℂ) ^ k := by
      intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e1] at hs
    exact mul_left_cancel₀ hG hs
  have hpab : pa = pb := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℝ) : ℂ))
    · intro m n hmn; simpa using hmn
    · intro n; exact hev n
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hpab
  simp only [pa, pb, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_ite_eq _ k, Finset.sum_ite_eq _ k, if_pos hk, if_pos hk] at hc
  exact hc
end Formalism.FourierDecayAlt.P.MAx3.L
