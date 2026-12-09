-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualBandMaskExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:22.635739+00:00
-- url     : https://prove2.me/submissions/27c89491-89ea-47c0-9221-93963f1b6ffd

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e6.hex_39.Thm_Renaud2019_Parisian_Bridges_controlledReserveCompactBound
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x T : ℝ) (hD : IsDividendStrategy 𝓕 D) (hT : 0 ≤ T) (ω : Ω) :
    let U := riskProcess L x D
    let R (n : ℕ) := |x|+(n:ℝ)+1
    let S (n : ℕ) (s : ℝ) := U s.toNNReal ω ∈ Icc (-R n) (R n) ∧
      ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R n) (R n)
    let A (n : ℕ) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, S n s}
    Monotone A ∧ (⋃ n, A n) = Icc (0:ℝ) T := by
  dsimp only
  let U := riskProcess L x D
  let R (n : ℕ) := |x|+(n:ℝ)+1
  let S (n : ℕ) (s : ℝ) := U s.toNNReal ω ∈ Icc (-R n) (R n) ∧
    ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R n) (R n)
  let A (n : ℕ) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, S n s}
  have hR : Monotone R := by
    intro a b hab
    dsimp [R]
    linarith [show (a:ℝ) ≤ (b:ℝ) from Nat.cast_le.mpr hab]
  have hA : Monotone A := by
    intro a b hab t ht
    rcases ht with ht|ht
    · exact Or.inl ht
    · refine Or.inr ⟨ht.1,fun s hs => ?_⟩
      have H := hR hab
      have hI : Icc (-R a) (R a) ⊆ Icc (-R b) (R b) := Icc_subset_Icc (neg_le_neg H) H
      exact ⟨hI (ht.2 s hs).1,fun q hq => hI ((ht.2 s hs).2 q hq)⟩
  refine ⟨hA,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    rcases hn with hZ|hP
    · rw [mem_singleton_iff.mp hZ]
      exact ⟨le_rfl,hT⟩
    · exact ⟨hP.1.1.le,hP.1.2⟩
  · intro ht
    obtain ⟨n,hn⟩ := Renaud2019.Parisian.Bridges.controlledReserveCompactBound L x D hD T.toNNReal ω
    have H : (n:ℝ)+1 ≤ R n := by dsimp [R]; linarith [abs_nonneg x]
    have hI : Icc (-((n:ℝ)+1)) ((n:ℝ)+1) ⊆ Icc (-R n) (R n) := Icc_subset_Icc (neg_le_neg H) H
    rcases ht.1.eq_or_lt with hZ|hP
    · exact mem_iUnion.mpr ⟨n,Or.inl hZ.symm⟩
    · apply mem_iUnion.mpr
      refine ⟨n,Or.inr ⟨⟨hP,ht.2⟩,fun s hs => ?_⟩⟩
      have hST : s.toNNReal ≤ T.toNNReal := Real.toNNReal_mono (hs.le.trans ht.2)
      exact ⟨hI (hn s.toNNReal hST),fun a ha => hI (hn _ (ha.trans hST))⟩
