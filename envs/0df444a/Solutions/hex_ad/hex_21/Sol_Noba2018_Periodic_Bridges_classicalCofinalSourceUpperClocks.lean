-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCofinalSourceUpperClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:52.990961+00:00
-- url     : https://prove2.me/submissions/1daa07a4-2274-4879-a14c-5e1e92aa33c0

import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem beforeStrictUpperPassage_le
    (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (b : ℝ)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < twoSidedExitUpTime X b ω) :
    X.X t ω ≤ b := by
  by_contra! h
  have h' : twoSidedExitUpTime X b ω ≤ (t : ℝ≥0∞) :=
    (iInf_le _ t).trans (iInf_le _ h)
  exact (not_lt_of_ge h') ht

/-- An adapted, monotone cofinal family of strict upper clocks for the original
source. No-positive-jumps makes the same deterministic bound valid at the
clock itself, with no first-moment hypothesis. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) :
    let S := fun k : ℕ => twoSidedExitUpTime X ((k : ℝ) + 1)
    (∀ k, IsStoppingTime 𝓕.rightCont (S k)) ∧
    (∀ ω, Monotone (fun k => S k ω)) ∧
    (∀ ω, (⨆ k : ℕ, S k ω) = ⊤) ∧
    ∀ ω k (t : ℝ≥0), (t : ℝ≥0∞) ≤ S k ω → X.X t ω ≤ (k : ℝ) + 1 := by
  let S := fun k : ℕ => twoSidedExitUpTime X ((k : ℝ) + 1)
  refine ⟨fun k => upperPassage_stopping_rightCont_filtration X _, ?_, ?_, ?_⟩
  · intro ω i j hij
    change S i ω ≤ twoSidedExitUpTime X ((j : ℝ) + 1) ω
    refine le_iInf fun t => le_iInf fun ht => ?_
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
      by
        have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        linarith
    exact (iInf_le _ t).trans (iInf_le _ (hij'.trans_lt ht))
  · intro ω
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro T
    have hL : ∀ t, ∃ l : ℝ,
        Tendsto (fun s => X.X s ω) (𝓝[<] t) (𝓝 l) := by
      intro t
      by_cases ht : 0 < t
      · exact X.leftLim ω t ht
      · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) (by positivity)
        subst t
        exact ⟨0, by simp⟩
    obtain ⟨c, hc⟩ :=
      ((Kyprianou.Ch09.McKean.compactAndDriftPathBounds
        (fun s => X.X s ω) (X.rightCont ω) hL).1 T).2
    obtain ⟨k, hk⟩ := exists_nat_gt c
    refine le_trans ?_ (le_iSup (fun k => S k ω) k)
    change (T : ℝ≥0∞) ≤ twoSidedExitUpTime X ((k : ℝ) + 1) ω
    refine le_iInf fun t => le_iInf fun ht => ?_
    by_contra! h
    have htT : t ≤ T := (ENNReal.coe_lt_coe.mp h).le
    have hl := hc (show X.X t ω ∈ (fun s => X.X s ω) '' Icc 0 T from
      ⟨t, ⟨by positivity, htT⟩, rfl⟩)
    change X.X t ω ≤ c at hl
    linarith
  · intro ω k t ht
    by_cases h0 : t = 0
    · subst t
      simp only [X.X_zero]
      positivity
    · have hp : 0 < t := pos_of_ne_zero h0
      obtain ⟨l, hl⟩ := X.leftLim ω t hp
      letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
      have hle : l ≤ (k : ℝ) + 1 := by
        apply le_of_tendsto hl
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact beforeStrictUpperPassage_le X ω _ s
          ((ENNReal.coe_lt_coe.mpr (show s < t from hs)).trans_le ht)
      exact (X.noPosJumps ω t l hp hl).trans hle


