-- Prove2me | solution 1 for Kyprianou.Ch07.tailRewardThresholdBoundsInfiniteMassV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:49:06.662102+00:00
-- url     : https://prove2.me/submissions/0bcc909f-d028-4502-b398-35458b7e294c

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → Measure ℝ) (hK : AEMeasurable K P)
    (hpre : ∀ᵐ w ∂P, ∀ n : ℕ, K w (Ico (0 : ℝ) (n : ℝ)) < ⊤)
    (q c : ENNReal) (hc : 0 < c)
    (h : ∀ n : ℕ, q ≤ P {w | c ≤ K w (Ici (n : ℝ))}) :
    q ≤ P {w | K w (Ici (0 : ℝ)) = ⊤} := by
  let A (n : ℕ) : Set Ω := {w | c ≤ K w (Ici (n : ℝ))}
  have hanti : Antitone A := by
    intro n m hnm w hw
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact hw.trans (measure_mono (Ici_subset_Ici.mpr hnm'))
  have hAm (n : ℕ) : NullMeasurableSet (A n) P := by
    have hm := (Measure.measurable_coe (s := Ici (n : ℝ)) measurableSet_Ici).comp_aemeasurable hK
    exact hm.nullMeasurable measurableSet_Ici
  have hh : q ≤ P (⋂ n, A n) := by
    rw [hanti.measure_iInter hAm ⟨0, measure_ne_top _ _⟩]
    exact le_iInf h
  have heq : (⋂ n, A n) =ᵐ[P] {w | K w (Ici (0 : ℝ)) = ⊤} := by
    filter_upwards [hpre] with w hw
    change (w ∈ ⋂ n, A n) = (K w (Ici (0 : ℝ)) = ⊤)
    simp only [Set.mem_iInter]
    apply propext
    constructor
    · intro hC
      by_contra ht
      let I (n : ℕ) : Set ℝ := Ici (n : ℝ)
      have ha : Antitone I := by
        intro n m hnm
        exact Ici_subset_Ici.mpr (by exact_mod_cast hnm)
      have hz : (⋂ n, I n) = ∅ := by
        ext t
        simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
        intro h'
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact (not_le_of_gt hn) (h' n)
      have hh' := ha.measure_iInter (μ := K w)
        (fun n => measurableSet_Ici.nullMeasurableSet)
        ⟨0, by simpa [I] using ht⟩
      rw [hz, measure_empty] at hh'
      have hle : c ≤ ⨅ n, K w (I n) := le_iInf hC
      exact (not_le_of_gt hc) (hh'.symm ▸ hle)
    · intro htop n
      by_contra hn
      have hfin : K w (Ici (n : ℝ)) < ⊤ :=
        (lt_of_not_ge hn).trans_le le_top
      have hu : Ico (0 : ℝ) (n : ℝ) ∪ Ici (n : ℝ) = Ici (0 : ℝ) := by
        ext t
        have hw' : (0 : ℝ) ≤ (n : ℝ) := by positivity
        simp only [Set.mem_union,Set.mem_Ico,Set.mem_Ici]
        constructor
        · rintro (⟨h0, _⟩ | hn')
          · exact h0
          · exact hw'.trans hn'
        · intro h0
          exact (lt_or_ge t (n : ℝ)).imp (fun hlt => ⟨h0, hlt⟩) id
      have hle := measure_union_le (μ := K w) (Ico (0 : ℝ) (n : ℝ)) (Ici (n : ℝ))
      rw [hu, htop] at hle
      exact (not_le_of_gt (ENNReal.add_lt_top.mpr ⟨hw n,hfin⟩)) hle
  exact hh.trans_eq (measure_congr heq)


