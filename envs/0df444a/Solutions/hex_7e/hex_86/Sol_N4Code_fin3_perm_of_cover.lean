-- Prove2me | solution 1 for N4Code.fin3_perm_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:34.315883+00:00
-- url     : https://prove2.me/submissions/c60d890b-4a83-410d-aaf1-f3d3df5ae784

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {t0 t1 t2 : Fin 3}
    (hcover : ∀ u : Fin 3, u = t1 ∨ u = t2 ∨ u = t0)
    (h12 : t1 ≠ t2) (h01 : t1 ≠ t0) (h02 : t2 ≠ t0) :
    ∃ p : Equiv (Fin 3) (Fin 3), p 0 = t1 ∧ p 1 = t2 ∧ p 2 = t0 := by
  let f : Fin 3 → Fin 3 := fun u =>
    if u = t1 then (0 : Fin 3)
    else if u = t2 then (1 : Fin 3)
    else (2 : Fin 3)
  let g : Fin 3 → Fin 3 := fun u =>
    if u.val = 0 then t1
    else if u.val = 1 then t2
    else t0
  have hleft : Function.LeftInverse g f := by
    intro u
    by_cases h1 : u = t1
    · simp [f, g, h1]
    · by_cases h2 : u = t2
      · simp [f, g, h2, h12.symm]
      · have hu : u = t0 := by
          rcases hcover u with h | h | h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact h
        simp [f, g, hu, h01.symm, h02.symm]
  have hright : Function.RightInverse g f := by
    intro u
    by_cases h0 : u.val = 0
    · have hu0 : u = (0 : Fin 3) := by
        apply Fin.ext
        exact h0
      simp [f, g, hu0]
    · by_cases h1 : u.val = 1
      · have hu1 : u = (1 : Fin 3) := by
          apply Fin.ext
          exact h1
        simp [f, g, hu1, h12.symm]
      · have hu2 : u.val = 2 := by omega
        have hu2' : u = (2 : Fin 3) := by
          apply Fin.ext
          exact hu2
        have hu0' : u ≠ (0 : Fin 3) := by
          intro h
          exact h0 (by simpa using congrArg Fin.val h)
        have hu1' : u ≠ (1 : Fin 3) := by
          intro h
          exact h1 (by simpa using congrArg Fin.val h)
        simp [f, g, hu2', h01.symm, h02.symm]
  let p : Fin 3 ≃ Fin 3 := ⟨g, f, hright, hleft⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · change g 0 = t1
    simp [g]
  · change g 1 = t2
    simp [g]
  · change g 2 = t0
    simp [g]
end N4Code
