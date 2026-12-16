-- Prove2me | solution 1 for RelativisticSpin.symplectic_sphere_classification
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:32:02.938679+00:00
-- url     : https://prove2.me/submissions/d6130646-21dc-4a69-9b14-492b9e6e677d

import Mathlib
import Definitions.hex_03.hex_95.Def_RelativisticSpin_Defs
namespace RelativisticSpin
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    IsSymplecticSphere n ↔ n = 2 := by
  constructor
  · rintro ⟨⟨c, hc⟩, _⟩
    by_contra hn2
    haveI : Subsingleton (H2Sphere n) := by
      unfold H2Sphere; rw [if_neg hn2]; infer_instance
    exact hc (Subsingleton.elim _ _)
  · rintro rfl
    refine ⟨⟨((1:ℝ) : H2Sphere 2), fun h => ?_⟩, ⟨1, rfl⟩⟩
    have h' : (1:ℝ) = 0 := h
    norm_num at h'
end RelativisticSpin
