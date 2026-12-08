-- Prove2me | solution 1 for Noba2018.Periodic.policy_measurability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:36:53.954584+00:00
-- url     : https://prove2.me/submissions/8483b7a7-891d-41ab-8bc2-6c7505d42577

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_a0.hex_ee.Thm_Noba2018_Periodic_clock_properties
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_1c.hex_c3.Thm_Noba2018_Periodic_measurable_strict_ruin_of_right_continuous

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (x : ℝ) (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) :
    Adapted 𝓕 (paid T a) ∧
    Measurable (Function.uncurry (paid T a)) ∧
    Measurable (Function.uncurry (reserve L x T a)) ∧
    Measurable (ruin L x T a) ∧
    (∀ᵐ ω ∂P, Monotone (fun t => paid T a t ω)) ∧
    (∀ ω t, ContinuousWithinAt (fun s => reserve L x T a s ω) (Ici t) t) ∧
    (∀ᵐ ω ∂P, ∀ n, Tendsto (fun s => reserve L x T a s ω)
      (𝓝[<] (T n ω)) (𝓝 (available L x T a n ω))) := by
  have hObs := observation_measurability L hL r T hT
  have hClock := (clock_properties L hL r hT.1 T hT).2.2
  have hAdapt := policy_paid_adapted L hL x T a ha hObs.2.1
  have hPath (ω : Ω) := paid_path_geometry T a ω
    (hT.2.2.1 ω).1 (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
  have hm : Measurable (Function.uncurry (paid T a)) := by
    change Measurable (fun z : ℝ≥0 × Ω => ∑' n, if T n z.2 ≤ z.1 then a n z.2 else 0)
    exact Measurable.tsum fun n =>
      Measurable.ite (measurableSet_le ((hT.2.1 n).comp measurable_snd) measurable_fst)
        ((ha.1 n).comp measurable_snd) measurable_const
  have hRes : Measurable (Function.uncurry (reserve L x T a)) :=
    (measurable_const.add hObs.1).sub hm
  have hRC (ω : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => reserve L x T a s ω) (Ici t) t :=
    (continuousWithinAt_const.add (L.rightCont ω t)).sub ((hPath ω).1 t)
  have hRuin : Measurable (ruin L x T a) :=
    measurable_strict_ruin_of_right_continuous (reserve L x T a)
       (fun t => hRes.comp (measurable_const.prodMk measurable_id)) hRC
  refine ⟨hAdapt,hm,hRes,hRuin,?_,hRC,?_⟩
  · filter_upwards [ha.2.1] with ω hω
    exact (hPath ω).2.2 fun n => (hω n).1
  · filter_upwards [hClock] with ω hω
    intro n
    have hLeft : Tendsto (fun t => L.X t ω) (𝓝[<] (T n ω)) (𝓝 (L.X (T n ω) ω)) :=
      (hω n).continuousWithinAt
    exact (tendsto_const_nhds.add hLeft).sub ((hPath ω).2.1 n)
