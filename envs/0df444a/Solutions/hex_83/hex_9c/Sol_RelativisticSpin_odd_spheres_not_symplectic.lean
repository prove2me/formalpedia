-- Prove2me | solution 1 for RelativisticSpin.odd_spheres_not_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:31:49.368461+00:00
-- url     : https://prove2.me/submissions/c5898502-1e05-40b7-a3fb-69e5bbbfc3ff

import Mathlib
import Definitions.hex_03.hex_95.Def_RelativisticSpin_Defs
namespace RelativisticSpin
theorem _root_.solution (n : ℕ) :
    ¬ IsSymplecticSphere (2 * n + 1) := by
  rintro ⟨_, he⟩
  exact (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n)) he
end RelativisticSpin
