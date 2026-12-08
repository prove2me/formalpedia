-- Prove2me | solution 1 for Noba2018.Periodic.observation_measurability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:55.221367+00:00
-- url     : https://prove2.me/submissions/6922f167-332a-4847-959f-79c0fb591773

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem _root_.solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (_hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    Measurable (Function.uncurry L.X) ∧
    (∀ n : ℕ, ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) ∧
    (∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω)) := by
  have hj : Measurable (Function.uncurry L.X) := chat04_levy_joint_time_state_measurable L
  obtain ⟨_,hTm,hpath,_,hN,_,_⟩ := hT
  refine ⟨hj,?_,fun n => hj.comp ((hTm n).prodMk measurable_id)⟩
  intro n t
  have he (ω : Ω) : T n ω ≤ t ↔ n < count T t ω := by
    rcases hpath ω with ⟨_,hmono,htop⟩
    have hex : ∃ k, t < T k ω := by
      obtain ⟨k,hk⟩ := ((tendsto_atTop.1 htop (t+1)).exists)
      exact ⟨k, (lt_add_of_pos_right _ zero_lt_one).trans_le hk⟩
    let k := Nat.find hex
    have hk : t < T k ω := Nat.find_spec hex
    have hk' (j : ℕ) : T j ω ≤ t ↔ j < k := by
      constructor
      · intro hj'
        exact lt_of_not_ge (fun hjk => (not_le_of_gt (hk.trans_le (hmono.monotone hjk))) hj')
      · intro hj'
        exact le_of_not_gt (Nat.find_min hex hj')
    have hcard : count T t ω = k := by
      unfold count
      let e : {j : ℕ // T j ω ≤ t} ≃ Fin k :=
        { toFun := fun j => ⟨j.1, (hk' j.1).mp j.2⟩
          invFun := fun j => ⟨j.1, (hk' j.1).mpr j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa using Nat.card_congr e
    simpa [hcard] using hk' n
  have hs : {ω | T n ω ≤ t} = {ω | n < count T t ω} := Set.ext he
  rw [hs]
  exact measurableSet_lt measurable_const (hN t)

end Noba2018.Periodic
