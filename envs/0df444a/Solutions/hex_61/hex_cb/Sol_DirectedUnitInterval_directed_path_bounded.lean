-- Prove2me | solution 1 for DirectedUnitInterval.directed_path_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:19:27.953239+00:00
-- url     : https://prove2.me/submissions/97d873b7-a9de-46b4-8617-3d68105611e3

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Theorems.hex_ce.hex_88.Thm_monotone_path_bounded


set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval
namespace DirectedUnitInterval
theorem _root_.solution {t₀ t₁ : I} {γ : Path t₀ t₁} (γ_dipath : IsDipath γ) : ∀ t, t₀ ≤ γ t ∧ γ t ≤ t₁ :=
  monotone_path_bounded γ_dipath
end DirectedUnitInterval
