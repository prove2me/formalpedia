-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx3.pres_chat2L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T18:05:54.459466+00:00
-- url     : https://prove2.me/submissions/a0cd20b1-9247-4ec5-8669-f05009a50c5f

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Theorems.hex_51.hex_bb.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_zero
import Theorems.hex_89.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_smul
import Theorems.hex_c6.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_const
import Theorems.hex_f3.hex_5f.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_mul
import Theorems.hex_9a.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_sub
import Theorems.hex_14.hex_5d.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_sum
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx3_pres_qminor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {i : Fin (r + 1)} {U₀ : Set (XX k r)}
namespace Formalism.FourierDecayAlt.P.Qx3
theorem _root_.solution (u : ℂ) (a a' β β' : Mx k r → Fin (mdim k r i) → ℂ)
    (ha : ∀ j, SmoothFam k r i U₀ (fun _ g => a g j)) (ha' : ∀ j, SmoothFam k r i U₀ (fun _ g => a' g j))
    (hβ : ∀ j, SmoothFam k r i U₀ (fun _ g => β g j)) (hβ' : ∀ j, SmoothFam k r i U₀ (fun _ g => β' g j)) :
    Pres (E := E) i U₀ (chat2L (EH k r) (posL k r i) u a a' β β') := by
  intro Φ h
  unfold chat2L
  refine sf_sum _ fun i₁ _ => sf_sum _ fun i₂ _ => sf_sum _ fun j₁ _ => sf_sum _ fun j₂ _ => ?_
  by_cases hc : i₁ < i₂ ∧ j₁ < j₂
  · simp only [if_pos hc]
    exact sf_smul (sf_mul (sf_mul (sf_const _) (sf_sub (sf_mul (hβ i₁) (hβ' i₂)) (sf_mul (hβ i₂) (hβ' i₁))))
      (sf_sub (sf_mul (ha j₁) (ha' j₂)) (sf_mul (ha j₂) (ha' j₁)))) (pres_qminor _ _ _ Φ h)
  · simp only [if_neg hc]
    exact sf_zero
end Formalism.FourierDecayAlt.P.Qx3
