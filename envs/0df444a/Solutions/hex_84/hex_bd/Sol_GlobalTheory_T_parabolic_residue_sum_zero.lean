-- Prove2me | solution 1 for GlobalTheory.T.parabolic_residue_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:45:22.109626+00:00
-- url     : https://prove2.me/submissions/3a92de96-d1b2-442f-bc7d-f868efcde89b

import Mathlib
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Theorems.hex_7f.hex_93.Thm_GlobalTheory_Chamber_ResM_residues_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : ℕ} (𝔞 : Submodule ℝ (A0 k)) (c : Finset (SV k) → A0 k → ℂ), IsGMFam 𝔞 c → ∀ Q ∈ parF 𝔞 ∅,
  ∀ b : A0 k, b ≠ 0 → ∀ x : A0 k, ⟪x, b⟫_ℝ = 0 →
  ∑ P ∈ parP 𝔞 Q, ∑ u ∈ (P \ Q).filter (fun u => ∃ r : ℝ, rt P u = r • b),
    ((√(Matrix.gram ℝ fun v : ↥(P \ Q) => rt P v).det : ℝ) : ℂ) * (∏ _v ∈ P \ Q, Complex.I)⁻¹ * c P x *
      ((⟪rt P u, b⟫_ℝ : ℂ)⁻¹ * ∏ v ∈ (P \ Q).erase u, (⟪x, rt P v⟫_ℝ : ℂ)⁻¹) = 0 := by
  first | exact @GlobalTheory.Chamber.ResM.residues_cancel | exact GlobalTheory.Chamber.ResM.residues_cancel | (intros; apply GlobalTheory.Chamber.ResM.residues_cancel <;> assumption)
end _root_.GlobalTheory.T
