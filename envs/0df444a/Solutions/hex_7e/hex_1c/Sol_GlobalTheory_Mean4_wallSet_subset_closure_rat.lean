-- Prove2me | solution 1 for GlobalTheory.Mean4.wallSet_subset_closure_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:01:51.797519+00:00
-- url     : https://prove2.me/submissions/74710bba-664c-47b3-a406-f8483fb16611

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_74.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWall
import Theorems.hex_1b.hex_b2.Thm_GlobalTheory_Mean4_wallSet_floor_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ⊆ closure {u | u ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ∧ ∀ τ i, ∃ q : ℚ, u τ i = (q : ℝ)} := by
  intro ι _ _ N j τ₀ _ hjN u hu
  have hN : 0 < N := by omega
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hM : (0 : ℝ) < 4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨_, ⟨wallSet_floor_mem j τ₀ hN (m + 1) (Nat.succ_pos m) u hu, fun τ i => ?_⟩, ?_⟩
  · refine ⟨(⌊(4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u τ i⌋ : ℤ) / (4 * (N : ℚ) * ((m + 1 : ℕ) : ℚ)), ?_⟩
    push_cast
    rfl
  · rw [dist_pi_lt_iff hε]
    intro τ
    rw [dist_pi_lt_iff hε]
    intro i
    have h1 := Int.floor_le ((4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u τ i)
    have h2 := Int.lt_floor_add_one ((4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u τ i)
    have h3 : 1 < ε * ((m + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)] at hm
      push_cast
      exact hm
    have h4 : 1 < ε * (4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) := by nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : ((⌊(4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u τ i⌋ : ℤ) : ℝ) / (4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ u τ i := by
        rw [div_le_iff₀ hM]; linarith
      linarith
    · have : u τ i - ε < ((⌊(4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u τ i⌋ : ℤ) : ℝ) / (4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        rw [lt_div_iff₀ hM]; nlinarith
      linarith
end GlobalTheory.Mean4
