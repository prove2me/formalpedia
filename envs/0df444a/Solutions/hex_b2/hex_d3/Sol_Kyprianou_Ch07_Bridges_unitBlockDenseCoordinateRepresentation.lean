-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.unitBlockDenseCoordinateRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:15:37.308368+00:00
-- url     : https://prove2.me/submissions/b6438e3d-a5e4-4a12-b194-b02ad652531f

import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (samples : Nat → NNReal) (hd : Dense (range samples))
    (h0 : (0 : NNReal) ∈ range samples) (h1 : (1 : NNReal) ∈ range samples)
    (n : Nat) :
    (∀ᵐ w ∂P, Kyprianou.Ch07.maximalUnitIncrement X n w =
      (⨆ i : Nat, if samples i ≤ 1 then
        ENNReal.ofReal |X ((n : NNReal) + samples i) w - X n w| else 0).toReal) := by
  filter_upwards [hX.2.2.2.2,
    Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P X hX] with w hw hb
  let f : NNReal → Real := fun t => |X ((n : NNReal) + t) w - X n w|
  have hr (u : NNReal) : ContinuousWithinAt f (Ici u) u := by
    have h := (hw ((n : NNReal) + u)).1.comp
      (continuousAt_const.add continuousAt_id).continuousWithinAt
      (show MapsTo (fun t : NNReal => (n : NNReal) + t)
        (Ici u) (Ici ((n : NNReal) + u)) from fun t ht => by
          change u ≤ t at ht
          change (n : NNReal) + u ≤ (n : NNReal) + t
          exact add_le_add_right ht _)
    exact (h.sub continuousWithinAt_const).abs
  have hz : f 0 = 0 := by simp [f]
  have hb' : BddAbove (range (fun s : Icc (0 : NNReal) 1 => f s.1)) := by
    refine ⟨Kyprianou.Ch07.maximalUnitIncrement X n w, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb n ((n : NNReal) + t.1) (by simp)
      (add_le_add_right t.2.2 _)
  have h := AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
    f hr hz samples hd h0 1 h1 hb'
  rw [h]
  unfold Kyprianou.Ch07.maximalUnitIncrement
  change sSup {z : Real | ∃ t : NNReal, (n : NNReal) ≤ t ∧
    t ≤ (n + 1 : NNReal) ∧ z = |X t w - X n w|} =
    ⨆ s : Icc (0 : NNReal) 1, f s.1
  rw [iSup]
  congr 1
  ext z
  constructor
  · rintro ⟨t, ht, htn, rfl⟩
    refine ⟨⟨t - (n : NNReal), bot_le, ?_⟩, ?_⟩
    · exact tsub_le_iff_right.mpr (by simpa [add_comm] using htn)
    · simp only [f, add_tsub_cancel_of_le ht]
  · rintro ⟨t, rfl⟩
    refine ⟨(n : NNReal) + t.1, by simp, add_le_add_right t.2.2 _, rfl⟩
