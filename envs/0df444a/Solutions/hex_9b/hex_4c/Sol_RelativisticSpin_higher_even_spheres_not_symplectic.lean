-- Prove2me | solution 1 for RelativisticSpin.higher_even_spheres_not_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:31:56.294041+00:00
-- url     : https://prove2.me/submissions/5b001371-ab44-4b5c-a5cd-6a163478cabb

import Mathlib
import Definitions.hex_03.hex_95.Def_RelativisticSpin_Defs
namespace RelativisticSpin
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsSymplecticSphere (2 * n) := by
  rintro ⟨⟨c, hc⟩, _⟩
  have hn2 : 2 * n ≠ 2 := by omega
  haveI : Subsingleton (H2Sphere (2 * n)) := by
    unfold H2Sphere; rw [if_neg hn2]; infer_instance
  exact hc (Subsingleton.elim _ _)
end RelativisticSpin
