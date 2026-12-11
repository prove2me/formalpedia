-- Prove2me | solution 2 for DiamondRigidity.broom_top3_diamond_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:46:19.695309+00:00
-- url     : https://prove2.me/submissions/f012324a-afb1-407e-b58c-9236e9fa12bf

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (k : Nat) (_hk : 3 ≤ k) :
    DiamondSaturated (broomPoset k) (fun _ => True) (broomTop3 (k := k)) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · -- Diamond-free: `broomTop3` has height 2, so no chain of length 3 (`a < b < d`) exists!
    intro a b c d ha hb _ hd hdiam
    rcases hdiam with ⟨⟨hab_le, hab_ne⟩, _, ⟨hbd_le, hbd_ne⟩, _, _⟩
    cases a <;> cases b <;> cases d <;>
      simp only [broomTop3, broomPoset, broomLe] at ha hb hd hab_le hbd_le
    all_goals first | contradiction | exact hab_ne rfl | exact hbd_ne rfl
  · -- Saturated: any missing element is `.stem j`, which forms `.stem j < {leafA, leafB} < topAB`!
    intro x _ hx
    cases x with
    | leafA => exact absurd trivial hx
    | leafB => exact absurd trivial hx
    | topAB => exact absurd trivial hx
    | stem j =>
      refine ⟨.stem j, .leafA, .leafB, .topAB, Or.inr rfl, Or.inl trivial, Or.inl trivial,
        Or.inl trivial, ?_⟩
      refine ⟨⟨trivial, fun h => nomatch h⟩,
              ⟨trivial, fun h => nomatch h⟩,
              ⟨trivial, fun h => nomatch h⟩,
              ⟨trivial, fun h => nomatch h⟩,
              ⟨fun h => h, fun h => h⟩⟩
