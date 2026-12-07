-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiMeas.random_time_evaluation_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:11:38.089682+00:00
-- url     : https://prove2.me/submissions/48528d41-30fc-497e-8b8a-97c0dc4049ac

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Evaluation of a right-continuous Lévy path at a measurable extended
random time is measurable, by dyadic approximation of the random time
from above. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (θ : Ω → Mass) (hθ : Measurable θ) :
    Measurable (fun ω => ENNReal.ofReal (X.path (θ ω).toNNReal ω)) := by
  classical
  let T : Ω → Time := fun ω => (θ ω).toNNReal
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hθ
  let J := fun (n : ℕ) (t : Time) => Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time) / (2 : Time)^n
  let E := fun (n : ℕ) (ω : Ω) => X.path (d n (J n (T ω))) ω
  have hE (n : ℕ) : Measurable (E n) := by
    have hm : Measurable (fun ω : Ω => J n (T ω)) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp hT).mul_const _)
    have hs : Measurable (fun p : ℕ × Ω => X.path (d n p.1) p.2) := by
      apply measurable_from_prod_countable_right
      intro k
      show Measurable (fun ω => X.path (d n k) ω)
      exact X.coordinate_measurable _
    exact hs.comp (hm.prodMk measurable_id)
  have hlim : ∀ ω : Ω, Tendsto (fun n : ℕ => E n ω) atTop
      (nhds (X.path (T ω) ω)) := by
    intro ω
    have ht : Tendsto (fun n : ℕ => d n (J n (T ω))) atTop
        (nhdsWithin (T ω) (Ici (T ω))) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (T ω),
        Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal (T ω))⟩
    exact (hX.1 ω (T ω)).comp ht
  exact ENNReal.measurable_ofReal.comp
    (measurable_of_tendsto_metrizable hE (tendsto_pi_nhds.mpr hlim))
