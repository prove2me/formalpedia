-- Prove2me | solution 1 for ssc_d1_packet_slots
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.018527+00:00
-- url     : https://prove2.me/submissions/a5d92ea1-4788-4195-97f6-a30e635e72c5

import Definitions.hex_a3.hex_c3.Def_SscSlots
import Mathlib.Data.Fintype.BigOperators
private theorem twice {r : ℕ} : Function.Involutive (Ssc.D1.slotCoordinate (r := r)) := by
  rintro ⟨⟨x,y⟩,b⟩
  rcases lt_trichotomy x y with lt | eq | gt
  · cases b <;> simp [Ssc.D1.slotCoordinate, lt.le, lt.ne, lt.ne', lt, not_lt_of_ge lt.le]
  · subst y
    cases b <;> simp [Ssc.D1.slotCoordinate]
  · cases b <;> simp [Ssc.D1.slotCoordinate, gt.le, gt.ne, gt.ne', gt, not_lt_of_ge gt.le]

theorem solution (a r H : ℕ) :
    Function.Involutive (Ssc.D1.packetSlots (a := a) (r := r) (H := H)) ∧
    (∀ (key : Fin H × Ssc.D1.Labels a r) (bits : Ssc.D1.SlotBits a) (i : Fin a),
      (Ssc.D1.packetSlots (key,bits)).1.2 i =
        (if bits i then max (key.2 i).1 (key.2 i).2 else min (key.2 i).1 (key.2 i).2,
         if bits i then min (key.2 i).1 (key.2 i).2 else max (key.2 i).1 (key.2 i).2)) ∧
    Fintype.card (Fin H × Ssc.D1.Labels a r) = H*(r*r)^a ∧ Fintype.card (Ssc.D1.SlotBits a) = 2^a := by
  refine ⟨?_,fun _ _ _ => rfl,?_,?_⟩
  · rintro ⟨⟨h,labels⟩,bits⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext i
        exact congrArg Prod.fst (twice (labels i,bits i))
    · funext i
      exact congrArg Prod.snd (twice (labels i,bits i))
  · simp [Ssc.D1.Labels]
  · simp [Ssc.D1.SlotBits]
