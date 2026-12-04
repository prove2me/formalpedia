-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.lagrange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:58:46.227238+00:00
-- url     : https://prove2.me/submissions/2ecb3a7a-d27f-4921-a312-9b3e0f10ba26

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (F : ℂ → M) (K : ℕ) (a : ℕ → M)
    (hF : ∀ t, F t = ∑ k ∈ Finset.range (K + 1), t ^ k • a k) :
    ∃ lam : ℕ → ℕ → ℂ, ∀ k ∈ Finset.range (K + 1), a k = ∑ m ∈ Finset.range (K + 1), lam k m • F m := by
  classical
  let v : Fin (K + 1) → ℂ := fun m => (m : ℂ)
  have hv : Function.Injective v := fun m n h => by
    have : ((m : ℕ) : ℂ) = ((n : ℕ) : ℂ) := h
    exact Fin.ext (by exact_mod_cast this)
  let V := Matrix.vandermonde v
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hv
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hdet)
  refine ⟨fun k m => if h : k < K + 1 ∧ m < K + 1 then V⁻¹ ⟨k, h.1⟩ ⟨m, h.2⟩ else 0, fun k hk => ?_⟩
  have hk' : k < K + 1 := Finset.mem_range.1 hk
  rw [← Fin.sum_univ_eq_sum_range (fun m => (if h : k < K + 1 ∧ m < K + 1 then V⁻¹ ⟨k, h.1⟩ ⟨m, h.2⟩ else 0) • F m)]
  simp only [Fin.is_lt, hk', and_self, dite_true]
  have e1 : ∀ m : Fin (K + 1), F m = ∑ k' : Fin (K + 1), V m k' • a k' := by
    intro m
    rw [hF, ← Fin.sum_univ_eq_sum_range (fun k => ((m : ℕ) : ℂ) ^ k • a k)]
    rfl
  simp only [e1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have e2 : ∀ k' : Fin (K + 1), ∑ m : Fin (K + 1), (V⁻¹ ⟨k, hk'⟩ m * V m k') • a k' = (V⁻¹ * V) ⟨k, hk'⟩ k' • a k' := by
    intro k'; rw [← Finset.sum_smul, Matrix.mul_apply]
  simp only [e2, hWV, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end Formalism.FourierDecayAlt.P.MAx3.PG
