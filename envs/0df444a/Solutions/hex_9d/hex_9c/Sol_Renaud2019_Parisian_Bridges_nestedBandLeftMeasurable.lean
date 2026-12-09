-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:53.369557+00:00
-- url     : https://prove2.me/submissions/5ddc7352-2cc0-4c06-b2e7-6f9bb76bd54f

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Rat.Cast.Order

open Set MeasureTheory Filter
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (S : ℝ → Set Ω)
    (hS : Antitone S) (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet {z : ℝ × Ω | ∀ s < z.1, z.2 ∈ S s} := by
  let A (q : ℚ) : Set (ℝ × Ω) := {z | (q:ℝ) < z.1 → z.2 ∈ S q}
  have hmA (q : ℚ) : MeasurableSet (A q) := by
    have H : A q = {z : ℝ × Ω | (q:ℝ) < z.1}ᶜ ∪ Prod.snd ⁻¹' (S q) := by
      ext z
      simp only [A,mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage]
      exact imp_iff_not_or
    rw [H]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union (measurable_snd (hm q))
  have he : {z : ℝ × Ω | ∀ s < z.1, z.2 ∈ S s} = ⋂ q : ℚ, A q := by
    ext z
    constructor
    · intro H
      exact mem_iInter.mpr (fun q => (show (q:ℝ) < z.1 → z.2 ∈ S q from H q))
    · intro H
      intro s hs
      obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hs
      have h := mem_iInter.mp H q
      exact hS hq₁.le (h hq₂)
  rw [he]
  exact MeasurableSet.iInter hmA
