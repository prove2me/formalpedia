-- Prove2me | solution 1 for Convexity.StdSimplex.image_coordinates_positiveInterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:50.690539+00:00
-- url     : https://prove2.me/submissions/b438dd78-be57-4e21-a7fb-daf12e68270c

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution :
    coordinates '' positiveInterior (ι := ι) = ProbabilityTheory.stdSimplexInterior := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.coordinates_mem, hs⟩
  · rintro ⟨hu, hp⟩
    exact ⟨ofCoordinates u hu, hp, rfl⟩
end Convexity.StdSimplex
