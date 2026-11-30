-- Prove2me | solution 1 for Nikodym.LowerBound.map_under_liesOver_under
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:17:33.578682+00:00
-- url     : https://prove2.me/submissions/f93bdf9b-ac94-4795-ad61-bb9fcfb31545

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution (𝔪 : Ideal S) :
    ((𝔪.under R).map (algebraMap R S)).LiesOver (𝔪.under R) :=
  ⟨le_antisymm Ideal.le_comap_map (Ideal.comap_mono (Ideal.map_le_iff_le_comap.mpr le_rfl))⟩
end Nikodym.LowerBound
