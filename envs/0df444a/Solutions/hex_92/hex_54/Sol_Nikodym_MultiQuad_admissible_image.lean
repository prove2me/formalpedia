-- Prove2me | solution 1 for Nikodym.MultiQuad.admissible_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:25.565658+00:00
-- url     : https://prove2.me/submissions/57325810-1e8a-4aee-90d6-56eba9c9f09f

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Admissible (univ.image r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact hr1 j
  · intro a ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact hsq j
  · intro a ha b hb hab
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨k, -, rfl⟩ := mem_image.1 hb
    exact hcop j k fun h ↦ hab (h ▸ rfl)
end Nikodym.MultiQuad
