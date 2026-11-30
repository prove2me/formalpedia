-- Prove2me | solution 1 for LateralTheory.E.E4.fg_subgroup_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:27.25628+00:00
-- url     : https://prove2.me/submissions/f6256bc7-4753-4e30-a8d9-70c318c9495d

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution (n : ℕ) (H : Subgroup (Multiplicative (Fin n → ℤ))) : Group.FG H := by
  have : IsNoetherian ℤ (Additive (Multiplicative (Fin n → ℤ))) :=
    isNoetherian_of_linearEquiv (AddEquiv.additiveMultiplicative (Fin n → ℤ)).symm.toIntLinearEquiv
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg]
  have := IsNoetherian.noetherian (R := ℤ) H.toAddSubgroup.toIntSubmodule
  exact (Submodule.fg_iff_addSubgroup_fg _).1 this
end LateralTheory.E.E4
