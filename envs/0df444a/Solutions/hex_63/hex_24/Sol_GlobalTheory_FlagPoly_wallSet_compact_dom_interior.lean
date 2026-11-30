-- Prove2me | solution 1 for GlobalTheory.FlagPoly.wallSet_compact_dom_interior
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:41.648901+00:00
-- url     : https://prove2.me/submissions/f3505469-6254-4f61-908f-28bc61774093

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_FlagPoly_isCompact_wallSet
import Theorems.hex_48.hex_a5.Thm_GlobalTheory_FlagPoly_dom_of_mem_wallSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
variable {ι : Type} {N : ℕ}
namespace GlobalTheory.FlagPoly
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → IsCompact (wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ)))) ∧ (∀ lam ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))), Dom lam) ∧ ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧ (∃ x ∈ U, GapZero j τ₀ x) ∧ ∀ x ∈ U, GapZero j τ₀ x → x ∈ wallSet j τ₀ (1 / (4 * (N : ℝ))) := by
  intro ι _ _ N j τ₀ hj hjN
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨isCompact_wallSet _ _ _, fun lam h => dom_of_mem_wallSet j τ₀ (by positivity) h, ?_⟩
  refine ⟨{x | (∀ τ i, |x τ i| < 1 / 2) ∧ ∀ τ (a b : Fin N), (b : ℕ) = a + 1 →
      ¬ (τ = τ₀ ∧ (b : ℕ) = j) → 1 / (4 * (N : ℝ)) < x τ a - x τ b}, ?_, ?_, ?_⟩
  · simp only [Set.setOf_and, Set.setOf_forall]
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun i =>
        isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun a =>
        isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)
  · refine ⟨fun τ i => ((if τ = τ₀ ∧ j ≤ (i : ℕ) then 1 else 0) - ((i : ℕ) : ℝ)) / (3 * N), ⟨?_, ?_⟩, ?_⟩
    · intro τ i
      have hi : ((i : ℕ) : ℝ) < N := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * N), div_lt_iff₀ (by positivity), abs_lt]
      split_ifs <;> constructor <;> linarith
    · intro τ a b hab hw
      have hb : ((b : ℕ) : ℝ) = ((a : ℕ) : ℝ) + 1 := by exact_mod_cast hab
      have hiff : (τ = τ₀ ∧ j ≤ (b : ℕ)) ↔ (τ = τ₀ ∧ j ≤ (a : ℕ)) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra h3
          exact hw ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
      simp only [hiff]
      rw [← sub_div, hb]
      have : ∀ t : ℝ, t - ((a : ℕ) : ℝ) - (t - (((a : ℕ) : ℝ) + 1)) = 1 := fun t => by ring
      rw [this]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · intro a b hab hb
      have hb' : ((b : ℕ) : ℝ) = ((a : ℕ) : ℝ) + 1 := by exact_mod_cast hab
      have h1 : ¬ j ≤ (a : ℕ) := by omega
      have h2 : j ≤ (b : ℕ) := by omega
      simp only [h1, h2, hb', and_true, and_false, if_true, if_false]
      ring
  · intro x hx hg
    exact ⟨fun τ i => (hx.1 τ i).le, hg, fun τ a b h1 h2 => (hx.2 τ a b h1 h2).le⟩
end GlobalTheory.FlagPoly
