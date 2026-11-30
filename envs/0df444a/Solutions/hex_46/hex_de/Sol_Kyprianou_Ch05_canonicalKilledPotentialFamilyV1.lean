-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalKilledPotentialFamilyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:13:04.376067+00:00
-- url     : https://prove2.me/submissions/c856aaea-2020-4787-8627-42c13bee3818

import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Construct the potential as a pushforward of weighted time times probability restricted to survival. The common measurable version agrees with the original process for all times outside one null set. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    ∃ U : ℝ → Measure ℝ, IsKilledPotentialFamily P Y death U := by
  classical
  obtain ⟨Z,hZ,he⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hKilled.1.1
  let f : ℝ × Omega → ℝ := fun z => Z (Real.toNNReal z.1) z.2
  have hf : Measurable f :=
    hZ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let A : Set (ℝ × Omega) := {z | (Real.toNNReal z.1 : WithTop NNReal) < death z.2}
  have hA : MeasurableSet A :=
    measurableSet_lt (by fun_prop) (hKilled.2.2.1.comp measurable_snd)
  let W : ℝ → Measure ℝ := fun q => (volume.restrict (Ici (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-q*t)))
  let U : ℝ → Measure ℝ := fun q => Measure.map f (((W q).prod P).restrict A)
  refine ⟨U, ?_⟩
  intro q hq
  refine ⟨hq, ?_⟩
  intro B hB
  change Measure.map f (((W q).prod P).restrict A) B = _
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB),
    Measure.prod_apply ((hf hB).inter hA)]
  change (∫⁻ t, P (Prod.mk t ⁻¹' (f ⁻¹' B ∩ A)) ∂W q) = _
  rw [show W q = _ from rfl, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) (measurable_measure_prodMk_left ((hf hB).inter hA))]
  apply lintegral_congr
  intro t
  change ENNReal.ofReal (Real.exp (-q*t)) * P (Prod.mk t ⁻¹' (f ⁻¹' B ∩ A)) = _
  congr 1
  apply measure_congr
  filter_upwards [he] with w hw
  apply propext
  change (Z (Real.toNNReal t) w ∈ B ∧ (Real.toNNReal t : WithTop NNReal) < death w) ↔
    ((Real.toNNReal t : WithTop NNReal) < death w ∧ Y (Real.toNNReal t) w ∈ B)
  rw [hw (Real.toNNReal t)]
  exact and_comm

