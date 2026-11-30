-- Prove2me | solution 1 for Nikodym.MultiQuad.not_isSquare_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:23.770757+00:00
-- url     : https://prove2.me/submissions/cc70d2d0-9208-4fe4-b6ec-e92b89d35cd2

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    ¬ IsSquare r := by
  rintro ⟨a, rfl⟩
  have : IsUnit a := hsq a dvd_rfl
  rw [Nat.isUnit_iff] at this
  subst this
  simp at hr1
end Nikodym.MultiQuad
