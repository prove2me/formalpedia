-- Prove2me | solution 1 for ssc_d1_group_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.133192+00:00
-- url     : https://prove2.me/submissions/e0940cb0-c9b7-4bc2-8b0c-0520e8900492

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments


theorem solution {n r : ℕ} (rows cols : Fin n → Fin r) (x y : Fin n → Bool) :
    (Ssc.D1.packAssignment rows cols).symm (Ssc.D1.packAssignment rows cols (x,y))=(x,y) ∧
    ∀ g, let bits := Ssc.D1.groupBits rows cols g (Ssc.D1.packAssignment rows cols (x,y) g)
         (∀ i, bits.1 i=y (Ssc.D1.groupedPosition rows ⟨g,i⟩)) ∧
         (∀ i, bits.2 i=x (Ssc.D1.groupedPosition cols ⟨g,i⟩)) ∧
         (∀ i, rows (Ssc.D1.groupedPosition rows ⟨g,i⟩)=g) ∧
         (∀ i, cols (Ssc.D1.groupedPosition cols ⟨g,i⟩)=g) := by
  refine ⟨(Ssc.D1.packAssignment rows cols).symm_apply_apply _,?_⟩
  intro g
  have unroll : Ssc.D1.groupBits rows cols g (Ssc.D1.packAssignment rows cols (x,y) g)=
      (Ssc.D1.readGroups rows y g,Ssc.D1.readGroups cols x g) := (Ssc.D1.groupBits rows cols g).apply_symm_apply _
  dsimp only
  rw [unroll]
  exact ⟨fun _ => rfl,fun _ => rfl,fun i => (Ssc.D1.portNumber rows g i).property,
    fun i => (Ssc.D1.portNumber cols g i).property⟩
