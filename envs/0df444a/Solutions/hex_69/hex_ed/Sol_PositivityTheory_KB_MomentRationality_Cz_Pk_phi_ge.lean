-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.phi_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:22.390048+00:00
-- url     : https://prove2.me/submissions/228559b8-d8d8-490d-bbc7-8cb06d73fcfe

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
import Theorems.hex_cf.hex_48.Thm_P2M_PositivityTheory_KB_MomentRationality_Cz_Pk_chain__81e59f36013e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : ∀ n : ℕ, (∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ) →
    (n : ℝ) * (t 0 - t n) - (n : ℝ) ^ 3 * τ ≤ ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h' : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ := fun k hk => h k (by omega)
    have IH := ih h'
    have hb : ∀ i ∈ range n, t n - t (n + 1) - n * τ ≤ t (i + 1) - t (n + 1) := by
      intro i hi
      have h3 := chain' t hτ h' (i := i + 1) (j := n) (by simp at hi; omega) le_rfl
      linarith
    have hs := Finset.sum_le_sum hb
    simp only [sum_const, card_range, nsmul_eq_mul] at hs
    rw [sum_range_succ (fun j => ∑ i ∈ range j, (t i - t j)) (n + 1),
      sum_range_succ' (fun i => t i - t (n + 1))]
    have hx : 0 ≤ (2 * (n : ℝ) ^ 2 + 3 * n + 1) * τ := by positivity
    push_cast
    nlinarith
end PositivityTheory.KB.MomentRationality.Cz.Pk
