-- Prove2me | solution 1 for DiamondRigidity.broom_top3_diamond_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:45:48.484189+00:00
-- url     : https://prove2.me/submissions/f03889a7-ce5a-4e73-84c2-8f32bdd455e6

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (k : Nat) (_hk : 3 ≤ k) :
    DiamondSaturated (broomPoset k) (fun _ => True) (broomTop3 (k := k)) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro a b c d ha hb hc hd h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    cases b <;> cases c <;> cases d <;> cases a <;>
      simp_all [Poset.lt, Poset.Incomp, broomPoset, broomLe, broomTop3]
  · intro x _ hx
    cases x with
    | stem j =>
      refine ⟨.stem j, .leafA, .leafB, .topAB, Or.inr rfl, Or.inl trivial, Or.inl trivial, Or.inl trivial, ?_⟩
      simp [IsDiamond, Poset.lt, Poset.Incomp, broomPoset, broomLe]
    | leafA => exact absurd trivial hx
    | leafB => exact absurd trivial hx
    | topAB => exact absurd trivial hx
