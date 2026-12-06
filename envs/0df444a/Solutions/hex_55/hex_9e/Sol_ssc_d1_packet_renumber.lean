-- Prove2me | solution 1 for ssc_d1_packet_renumber
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.976683+00:00
-- url     : https://prove2.me/submissions/8f9a06fb-de68-45aa-b99d-29fd7d7ed63c

import Definitions.hex_88.hex_f0.Def_SscPacketEntry


theorem solution {S T R : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] [CommSemiring R]
    (e : S ≃ T) (rows : List (R × (T→R))) (target : T→ℕ) :
    Ssc.D1.packetCoeff (rows.map (fun row => (row.1,fun i => row.2 (e i)))) (fun i=>target (e i))=
      Ssc.D1.packetCoeff rows target := by
  induction rows generalizing target with
  | nil =>
    simp only [List.map_nil,Ssc.D1.packetCoeff]
    have all : (∀ i, target (e i)=0) ↔ ∀ j, target j=0 :=
      ⟨fun h j => by simpa using h (e.symm j),fun h i => h _⟩
    simp [all]
  | cons row rows ih =>
    simp only [List.map_cons,Ssc.D1.packetCoeff,ih]
    apply congrArg (fun y : R => row.1 * Ssc.D1.packetCoeff rows target + y)
    apply Fintype.sum_equiv e
    intro i
    by_cases zero : target (e i)=0
    · simp [zero]
    · simp only [zero,if_false]
      congr 1
      let rest := fun j => if j=e i then target j-1 else target j
      have eq : (fun w : S => if w=i then target (e w)-1 else target (e w))=(fun w=>rest (e w)) := by
        funext w
        simp only [rest,e.injective.eq_iff]
      rw [eq]
      exact ih rest
