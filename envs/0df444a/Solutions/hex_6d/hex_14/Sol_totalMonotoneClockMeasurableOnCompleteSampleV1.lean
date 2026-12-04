-- Prove2me | solution 1 for totalMonotoneClockMeasurableOnCompleteSampleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:05:17.277146+00:00
-- url     : https://prove2.me/submissions/43cbb074-21da-4012-9e7a-e55e03a55834

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- On a complete space, the lifetime of an almost surely monotone
nonnegative clock is measurable. Its total clock is determined by
cofinal integer samples on the good set, not by a raw uncountable
supremum decoder on arbitrary paths. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete]
    (L : NNReal → Ω → NNReal)
    (hL : ∀ t, Measurable (L t))
    (hM : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    Measurable (fun w => sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)) := by
  let M (w : Ω) : WithTop NNReal := ⨆ n : ℕ, (L (n:NNReal) w:WithTop NNReal)
  have hM0 : Measurable M :=
    Measurable.iSup (fun n => WithTop.measurable_coe.comp (hL n))
  have he : M =ᵐ[P] fun w => sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ) := by
    filter_upwards [hM] with w hw
    change (⨆ n : ℕ, (L (n:NNReal) w:WithTop NNReal)) =
      sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    apply le_antisymm
    · apply iSup_le
      intro n
      exact le_sSup ⟨(n:NNReal),mem_univ _,rfl⟩
    · apply sSup_le
      rintro _ ⟨t,_,rfl⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      calc
        (L t w:WithTop NNReal) ≤ (L (n:NNReal) w:WithTop NNReal) :=
          WithTop.coe_le_coe.mpr (hw hn)
        _ ≤ ⨆ j : ℕ, (L (j:NNReal) w:WithTop NNReal) :=
          le_iSup (fun j : ℕ => (L (j:NNReal) w:WithTop NNReal)) n
  exact (aemeasurable_iff_measurable (μ := P)).mp (hM0.aemeasurable.congr he)
