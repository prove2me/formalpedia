-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.leib_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:14:00.896373+00:00
-- url     : https://prove2.me/submissions/437d85d6-8ae1-440a-a5cd-2f2cb6f66d8c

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
import Theorems.hex_54.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_L_polyIn_coeff_span
import Theorems.hex_ce.hex_0b.Thm_Formalism_FourierDecayAlt_P_MAx3_L_mat_leibniz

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (P : M.Par) (X : ℂ → A P (DQ P)) (y : ℂ) (σ : ℝ) (d : ℕ)
    (hpolyIn : PolyIn (fun t => X (y + t)) d)
    (hconj : ∀ s : ℝ, Gs P (-s) * X y * Gs P s = X (y + ((σ * s : ℝ) : ℂ)))
    (hmem : ∀ t, X t ∈ JetMatrixAlgebra P) (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) :
    ∃ a : ℕ → A P (DQ P), (∀ k, a k ∈ Submodule.span ℂ (Set.range fun n : Fin (d + 1) => X (y + n))) ∧
      X y * sc P (DQ P) (Fq P φ 0) = ∑ p ∈ Finset.range (d + 1), sc P (DQ P) (Fq P φ p) * (((σ : ℂ) ^ p) • a p) := by
  obtain ⟨a, ha⟩ := hpolyIn
  set a' : ℕ → A P (DQ P) := fun k => if k < d + 1 then a k else 0
  have ha' : ∀ t, X (y + t) = ∑ k ∈ Finset.range (d + 1), t ^ k • a' k := fun t => by
    rw [show X (y + t) = (fun t => X (y + t)) t from rfl, ha t]
    exact Finset.sum_congr rfl fun k hk => by simp only [a']; rw [if_pos (Finset.mem_range.1 hk)]
  have hspan : ∀ k, a' k ∈ Submodule.span ℂ (Set.range fun n : Fin (d + 1) => X (y + n)) := by
    intro k
    by_cases hk : k < d + 1
    · have := polyIn_coeff_span (fun t => X (y + t)) d a' ha' k (Finset.mem_range.2 hk)
      simpa using this
    · have : a' k = 0 := by simp only [a']; rw [if_neg hk]
      rw [this]; exact Submodule.zero_mem _
  have hsub : Submodule.span ℂ (Set.range fun n : Fin (d + 1) => X (y + n)) ≤ Subalgebra.toSubmodule (JetMatrixAlgebra P) :=
    Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hmem _)
  refine ⟨a', hspan, mat_leibniz P X y σ d a' ha' hconj (fun π π' => ((hmem y) π π').1) (fun k π π' => ?_) φ hφ⟩
  exact ((hsub (hspan k)) π π').2
end Formalism.FourierDecayAlt.P.MAx3.L
