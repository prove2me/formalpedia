-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_gap_hypotheses_e73c32b7da7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:21.524464+00:00
-- url     : https://prove2.me/submissions/a55ecbad-55b7-4a56-9401-92470aeb1fa0

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg
import Theorems.hex_85.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    let V := sampleSystem a ha₀ ha₁
    (0 : ℝ) < 1 / 8 ∧ lamK ∈ Kset 1 (0 : Fin 3) (1 / 8) ∧ (10 : ℝ) ≤ ((1000 : ℕ) : ℝ) ∧
      2 + 8 * (Fintype.card (Fin 3) : ℝ) / (1 / 8) ≤ ((1000 : ℕ) : ℝ) ∧
      2 * tauB (Fin 3) 1000 + V.C7 * sB (Fin 3) 1000 ≤ 1 / 2 ∧ V.C7 * tauB (Fin 3) 1000 ≤ 1 ∧
      V.C7 * sB (Fin 3) 1000 ≤ 1 / 8 / 2 := by
  intro V
  have hC : V.C7 = 0 := by
    show 2 * ‖(0 : Fin 3 × Fin 2 → ℝ)‖ = 0
    simp
  refine ⟨by norm_num, lamK_mem.1, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    simp [hC, tauB, kappa] <;> norm_num
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
