-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PhysicalMarkBorelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:17:43.954512+00:00
-- url     : https://prove2.me/submissions/695050f1-e9a3-4f2d-af09-6a9c2d43b14e

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Theorems.hex_a8.hex_63.Thm_Kyprianou_Ch04_exercise45CutoffWeightBorelV1
import Theorems.hex_16.hex_f6.Thm_Kyprianou_Ch04_exercise45PhysicalMarkLIntegralTsumV1
import Theorems.hex_9c.hex_99.Thm_Kyprianou_Ch04_rightContinuousTimeMeasurableV1
import Theorems.hex_5a.hex_ad.Thm_Kyprianou_Ch04_leftLimitTimeMeasurableV1
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The signed physical jump integral is a universal Borel path functional on finite integrable windows. -/
theorem solution (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    ∃ G : (NNReal → ℝ) → ℝ, Measurable G ∧
      ∀ (f l : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t))) →
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B)
          (Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
            (fun t (_ : Unit) => l t) ()) →
        G f = ∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ B, z.2
          ∂(Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
            (fun t (_ : Unit) => l t) ()) := by
  obtain ⟨G,H,hG,hH,hRep⟩ := Kyprianou.Ch04.exercise45CutoffWeightBorelV1 T B hB h0
  refine ⟨fun f => (G f).toReal - (H f).toReal,
    (ENNReal.measurable_toReal.comp hG).sub (ENNReal.measurable_toReal.comp hH),?_⟩
  intro f l hf hl hI
  have hmf := Kyprianou.Ch04.rightContinuousTimeMeasurableV1 f hf
  have hml := Kyprianou.Ch04.leftLimitTimeMeasurableV1 f l hmf hl
  have hleft (t : NNReal) (ht : 0 < t) : leftLim f t = l t := by
    haveI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact leftLim_eq_of_tendsto (hl t ht)
  obtain ⟨hGp,hHp⟩ := hRep f hf (fun t ht => ⟨l t,hl t ht⟩)
  have hP := Kyprianou.Ch04.exercise45PhysicalMarkLIntegralTsumV1
    (fun t (_ : Unit) => f t) (fun t (_ : Unit) => l t) () hmf hml T B hB h0
    ENNReal.ofReal ENNReal.measurable_ofReal
  have hN := Kyprianou.Ch04.exercise45PhysicalMarkLIntegralTsumV1
    (fun t (_ : Unit) => f t) (fun t (_ : Unit) => l t) () hmf hml T B hB h0
    (fun x => ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_id.neg)
  change (G f).toReal - (H f).toReal = _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI,hP,hN,hGp,hHp]
  congr 1
  · congr 1
    apply tsum_congr
    intro t
    rw [hleft t t.2.1]
    split_ifs <;> simp
  · congr 1
    apply tsum_congr
    intro t
    rw [hleft t t.2.1]
    split_ifs <;> simp
