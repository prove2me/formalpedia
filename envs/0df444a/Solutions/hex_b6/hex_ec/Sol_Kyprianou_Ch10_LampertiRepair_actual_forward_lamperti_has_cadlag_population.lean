-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_cadlag_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:51:45.87199+00:00
-- url     : https://prove2.me/submissions/6a92182b-44ef-4649-8eca-509968e7303d

import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_b3.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_actual_infinite_forward_inverse_forces_escape
import Theorems.hex_a4.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_has_left_limits
import Theorems.hex_18.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_is_right_continuous
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hExp : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law x) kill T.killing)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hRead : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasCadlagPaths Y := by
  intro x
  rw [hLaw]
  have hInv (w : Ω) (t : Time) :
      Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤ Levy.firstStrictNegative X.path w :=
    Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun s => X.path s w) (hX.1 w) t
  by_cases hx : 0 < x
  · have hEsc : ∀ᵐ w ∂X.law (x : ℝ), ∀ n : ℕ, kill w = ⊤ →
        Clock.inverse (Clock.reciprocal X.path w) ((n : Time) : Mass) = ⊤ →
          Tendsto (fun s : Time => X.path s w) atTop atTop :=
      ae_all_iff.mpr (fun n => Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_inverse_forces_escape X hX T kill hM hI hK x (n : Time) 1
        (hExp x hx) (by norm_num))
    filter_upwards [hRead x hx,hEsc] with w hw he
    have H (t : Time) (hk : kill w = ⊤)
        (hθ : Clock.inverse (Clock.reciprocal X.path w) (t : Mass) = ⊤) :
        Tendsto (fun s : Time => X.path s w) atTop atTop := by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      have hMon : Monotone (Clock.inverse (Clock.reciprocal X.path w)) :=
        fun _ _ hab => sInf_le_sInf (fun _ hz => ⟨hz.1,hab.trans_lt hz.2⟩)
      have hh := hMon (ENNReal.coe_le_coe.mpr hn.le)
      exact he n hk (top_unique (hθ ▸ hh))
    constructor
    · intro t
      simpa only [hw] using (Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous X w kill (hX.1 w) (hInv w) t).tendsto
    · intro t ht
      simpa only [hw] using Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_has_left_limits X w kill (hInv w) H t ht
  · have hx0 : x = 0 := le_antisymm (le_of_not_gt hx) zero_le
    subst x
    rw [hLaw 0] at hZero
    filter_upwards [hZero] with w hAll
    simp only [hAll]
    exact ⟨fun _ => tendsto_const_nhds,fun _ _ => ⟨0,tendsto_const_nhds⟩⟩
