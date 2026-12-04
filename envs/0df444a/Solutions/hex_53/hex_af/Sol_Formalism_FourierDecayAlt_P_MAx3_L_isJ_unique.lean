-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.isJ_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:28.771212+00:00
-- url     : https://prove2.me/submissions/5cdb72fb-3fed-4436-96cd-bc822bcc9d47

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
import Theorems.hex_68.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_smoothLog_rpow
import Theorems.hex_eb.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_group
import Theorems.hex_99.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_L_group_unique
import Theorems.hex_66.hex_96.Thm_Formalism_FourierDecayAlt_P_LEx1_smoothLog_rpow
import Theorems.hex_2d.hex_ea.Thm_Formalism_FourierDecayAlt_P_LEx2_smoothLog_rpow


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
theorem _root_.solution {F F' : (ℝ → ℝ) → SmQ P.r P.TT} (hF : IsJ P F) (hF' : IsJ P F')
    (h : ∀ s : ℝ, F (fun x : ℝ => x ^ s) = F' (fun x : ℝ => x ^ s)) :
    ∀ φ, LE.SmoothLog φ → F φ = F' φ := by
  obtain ⟨K1, a, ha⟩ := isJ_group P hF
  obtain ⟨K2, b, hb⟩ := isJ_group P hF'

  set K := max K1 K2
  have pad : ∀ (K0 : ℕ) (c : ℕ → SmQ P.r P.TT), K0 ≤ K → ∀ φ, ∑ k ∈ Finset.range (K0 + 1), Phi P φ k * c k =
      ∑ k ∈ Finset.range (K + 1), Phi P φ k * (if k ≤ K0 then c k else 0) := by
    intro K0 c hK φ
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hK)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (K0 + 1) (K + 1)) (fun k hk => by
      rw [if_neg (by simp [Finset.mem_Ico] at hk; omega), mul_zero]), add_zero]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos (by simp at hk; omega)]
  have hu := group_unique P K (fun k => if k ≤ K1 then a k else 0) (fun k => if k ≤ K2 then b k else 0) (fun s => by
    rw [← pad K1 a (le_max_left _ _), ← pad K2 b (le_max_right _ _), ← ha _ (G.smoothLog_rpow s),
      ← hb _ (G.smoothLog_rpow s)]
    exact h s)
  intro φ hφ
  rw [ha φ hφ, hb φ hφ, pad K1 a (le_max_left _ _), pad K2 b (le_max_right _ _)]
  exact Finset.sum_congr rfl fun k hk => by rw [hu k hk]
end Formalism.FourierDecayAlt.P.MAx3.L
