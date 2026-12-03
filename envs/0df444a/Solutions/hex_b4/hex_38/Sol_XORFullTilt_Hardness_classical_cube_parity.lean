-- Prove2me | solution 1 for XORFullTilt.Hardness.classical_cube_parity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:53.818185+00:00
-- url     : https://prove2.me/submissions/96032aa8-163a-4b89-9736-42f103caf6a5

import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open XORFullTilt.Hardness

private theorem cube_bounds (g h : Fin 4 → Bool) :
    deterministicValue cube.game g h ≤ (3 / 4 : ℝ) ∧
      (fourParity g = true → deterministicValue cube.game g h ≤ (5 / 8 : ℝ)) := by
  cases hg0 : g 0 <;> cases hg1 : g 1 <;>
    cases hg2 : g 2 <;> cases hg3 : g 3 <;>
    cases hh0 : h 0 <;> cases hh1 : h 1 <;>
    cases hh2 : h 2 <;> cases hh3 : h 3 <;>
    simp +decide [deterministicValue, cube, fourParity, Fin.sum_univ_four,
      hg0, hg1, hg2, hg3, hh0, hh1, hh2, hh3] <;> norm_num

private theorem cube_even_witness :
    deterministicValue cube.game (fun _ => false) (fun _ => true) = (3 / 4 : ℝ) := by
  simp +decide [deterministicValue, cube, Fin.sum_univ_four] <;> norm_num

private theorem cube_odd_witness :
    deterministicValue cube.game ![true, false, false, false] (fun _ => true) =
      (5 / 8 : ℝ) := by
  simp +decide [deterministicValue, cube, Fin.sum_univ_four] <;> norm_num

theorem solution :
    classicalValue cube.game = (3 / 4 : ℝ) ∧
    (∃ g h : Fin 4 → Bool, fourParity g = false ∧
      deterministicValue cube.game g h = (3 / 4 : ℝ)) ∧
    (∀ g h : Fin 4 → Bool, fourParity g = true →
      deterministicValue cube.game g h ≤ (5 / 8 : ℝ)) ∧
    (∃ g h : Fin 4 → Bool, fourParity g = true ∧
      deterministicValue cube.game g h = (5 / 8 : ℝ)) := by
  have hmem : (3 / 4 : ℝ) ∈
      {v | ∃ g h : Fin 4 → Bool, v = deterministicValue cube.game g h} :=
    ⟨fun _ => false, fun _ => true, cube_even_witness.symm⟩
  have hbound : BddAbove
      {v | ∃ g h : Fin 4 → Bool, v = deterministicValue cube.game g h} := by
    refine ⟨3 / 4, ?_⟩
    rintro v ⟨g, h, rfl⟩
    exact (cube_bounds g h).1
  refine ⟨?_, ⟨fun _ => false, fun _ => true, rfl, cube_even_witness⟩,
    (fun g h => (cube_bounds g h).2),
    ⟨![true, false, false, false], fun _ => true, rfl, cube_odd_witness⟩⟩
  change sSup {v | ∃ g h : Fin 4 → Bool, v = deterministicValue cube.game g h} = 3 / 4
  apply le_antisymm
  · apply csSup_le ⟨3 / 4, hmem⟩
    rintro v ⟨g, h, rfl⟩
    exact (cube_bounds g h).1
  · exact le_csSup hbound hmem
