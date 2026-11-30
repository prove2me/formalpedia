-- Prove2me | solution 1 for GlobalTheory.Chamber.ResM.residues_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:59.289955+00:00
-- url     : https://prove2.me/submissions/197f65d5-907e-4916-ba3a-d8b55c30c463

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Theorems.hex_37.hex_5f.Thm_GlobalTheory_Chamber_ResM_term_eq
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_Chamber_ResM_flip_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}
namespace GlobalTheory.Chamber.ResM
theorem _root_.solution {k : ℕ} (𝔞 : Submodule ℝ (A0 k)) (c : Finset (SV k) → A0 k → ℂ) (hc : IsGMFam 𝔞 c)
    (Q : Finset (SV k)) (_hQ : Q ∈ parF 𝔞 ∅) (b : A0 k) (_hb : b ≠ 0) (x : A0 k) (hx : ⟪x, b⟫_ℝ = 0) :
    ∑ P ∈ parP 𝔞 Q, ∑ u ∈ (P \ Q).filter (fun u => ∃ r : ℝ, rt P u = r • b),
      ((√(Matrix.gram ℝ fun v : ↥(P \ Q) => rt P v).det : ℝ) : ℂ) * (∏ _v ∈ P \ Q, Complex.I)⁻¹ * c P x *
        ((⟪rt P u, b⟫_ℝ : ℂ)⁻¹ * ∏ v ∈ (P \ Q).erase u, (⟪x, rt P v⟫_ℝ : ℂ)⁻¹) = 0 := by
  change ∑ P ∈ parP 𝔞 Q, ∑ u ∈ (P \ Q).filter (fun u => ∃ r : ℝ, rt P u = r • b), term Q c b x P u = 0
  rw [sum_sigma']
  refine sum_involution
    (fun a _ => ⟨insert (flipOf (a.1.erase a.2) a.2) (a.1.erase a.2), flipOf (a.1.erase a.2) a.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨P, u⟩ ha
    obtain ⟨hP, hu⟩ := mem_sigma.1 ha
    obtain ⟨hu, r, hr⟩ := mem_filter.1 hu
    obtain ⟨h1, h2, h3, h4, -, -⟩ := flip_facts hP hu
    dsimp only at *
    have hx' : ⟪x, rt P u⟫_ℝ = 0 := by rw [hr, inner_smul_right, hx, mul_zero]
    rw [term_eq hc hP hu hx', term_eq hc h1 h2 (by rw [h3, inner_neg_right, hx', neg_zero]), h3, h4, norm_neg,
      inner_neg_left]
    push_cast
    rw [inv_neg]
    ring
  · rintro ⟨P, u⟩ ha _ e
    obtain ⟨hP, hu⟩ := mem_sigma.1 ha
    obtain ⟨-, -, -, -, h5, -⟩ := flip_facts hP (mem_filter.1 hu).1
    exact h5 (congrArg (fun a : (_ : Finset (SV k)) × SV k => a.2) e)
  · rintro ⟨P, u⟩ ha
    obtain ⟨hP, hu⟩ := mem_sigma.1 ha
    obtain ⟨hu, r, hr⟩ := mem_filter.1 hu
    obtain ⟨h1, h2, h3, -, -, -⟩ := flip_facts hP hu
    exact mem_sigma.2 ⟨h1, mem_filter.2 ⟨h2, -r, by rw [h3, hr, neg_smul]⟩⟩
  · rintro ⟨P, u⟩ ha
    obtain ⟨hP, hu⟩ := mem_sigma.1 ha
    have hu' := (mem_filter.1 hu).1
    obtain ⟨-, -, -, h4, -, h6⟩ := flip_facts hP hu'
    dsimp only at *
    rw [h4, h6, insert_erase (mem_sdiff.1 hu').1]
end GlobalTheory.Chamber.ResM
