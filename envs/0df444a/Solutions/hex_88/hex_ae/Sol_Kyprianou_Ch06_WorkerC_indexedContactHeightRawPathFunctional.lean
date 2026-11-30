-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.indexedContactHeightRawPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:32:34.219017+00:00
-- url     : https://prove2.me/submissions/d98c3f9e-d0fe-432c-a0be-a6394a551a31

import Theorems.hex_ed.hex_a6.Thm_Kyprianou_Ch01_measurableDyadicCeilingRandomEvaluation
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable sequence of contact-time functionals admits measurable
height functionals agreeing with evaluation on right-continuous paths. -/
theorem solution (H : (NNReal → Real) → Nat → WithTop NNReal)
    (hH : Measurable H) :
    ∃ Y : (NNReal → Real) → Nat → NNReal × NNReal, Measurable Y ∧
      ∀ z : NNReal → Real,
        (∀ t, ContinuousWithinAt z (Ici t) t) → ∀ n,
        Y z n = ((H z n).untopD 0,(z ((H z n).untopD 0)).toNNReal) := by
  classical
  let T (n : Nat) (z : NNReal → Real) : NNReal := (H z n).untopD 0
  have hT (n : Nat) : Measurable (T n) :=
    (WithTop.measurable_untopD 0).comp ((measurable_pi_apply n).comp hH)
  let V (n k : Nat) (z : NNReal → Real) : Real :=
    z ((⌈T n z * (2 : NNReal)^k⌉₊ : NNReal) / (2 : NNReal)^k)
  have hV (n k : Nat) : Measurable (V n k) :=
    Kyprianou.Ch01.measurableDyadicCeilingRandomEvaluation
      (fun t z => z t) (fun t => measurable_pi_apply t) (T n) (hT n) k
  let G (n : Nat) (z : NNReal → Real) : Real := limUnder atTop (fun k : Nat => V n k z)
  have hG (n : Nat) : Measurable (G n) :=
    (StronglyMeasurable.limUnder (fun k => (hV n k).stronglyMeasurable)).measurable
  refine ⟨fun z n => (T n z,(G n z).toNNReal),?_,?_⟩
  · exact measurable_pi_lambda _ (fun n => (hT n).prodMk (measurable_real_toNNReal.comp (hG n)))
  · intro z hz n
    have hlim : Tendsto (fun k : Nat => V n k z) atTop (𝓝 (z (T n z))) := by
      have ht : Tendsto (fun k : Nat =>
          (⌈T n z * (2 : NNReal)^k⌉₊ : NNReal) / (2 : NNReal)^k)
          atTop (nhdsWithin (T n z) (Ici (T n z))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · exact AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (T n z)
        · exact Eventually.of_forall (fun k =>
            AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal (T n z) k)
      exact (hz (T n z)).tendsto.comp ht
    have he : G n z = z (T n z) := hlim.limUnder_eq
    change (T n z,(G n z).toNNReal) = _
    rw [he]
