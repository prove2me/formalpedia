-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise617Gen.embA_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:26.29522+00:00
-- url     : https://prove2.me/submissions/3a8cbec3-5db8-4194-97c3-df8013d970a8

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]
variable {A : Type} [DecidableEq A] [Inhabited A]
namespace Scott1980.Neighborhood.Exercise617Gen
theorem _root_.solution {a : A} {X : Set (Strn A)} (hX : X.Nonempty) : (embA a X).Nonempty := by
  obtain ⟨w', hw'⟩ := hX; exact ⟨a :: w', w', rfl, hw'⟩
end Scott1980.Neighborhood.Exercise617Gen
