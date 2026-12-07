-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:50:43.07725+00:00
-- url     : https://prove2.me/submissions/20273ca3-0854-4e94-900c-597618e2267f

import Theorems.hex_f0.hex_8e.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_explosion_probability_short_step_bound
import Theorems.hex_23.hex_1f.Thm_Kyprianou_Ch10_ProgenyClock_first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion
import Theorems.hex_93.hex_6b.Thm_Kyprianou_Ch10_ProgenyClock_bounded_to_infinite_jump_has_zero_probability
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (x a : Time) (hxa : x ≤ a) (hID : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hM : HasPathMarkov Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y) :
    ∀ᵐ w ∂Y.law x, ∀ τ : Time, upcross Y a w = (τ : Mass) →
      Y.process τ w < ⊤ := by
  obtain ⟨c,_,hr,hBound⟩ := Kyprianou.Ch10.ProgenyClock.no_killing_explosion_probability_short_step_bound Y T hID hk hM
  exact Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion Y x a hxa hAbs
    (Kyprianou.Ch10.ProgenyClock.bounded_to_infinite_jump_has_zero_probability Y x a c hr fun s h => hBound s h x a)

