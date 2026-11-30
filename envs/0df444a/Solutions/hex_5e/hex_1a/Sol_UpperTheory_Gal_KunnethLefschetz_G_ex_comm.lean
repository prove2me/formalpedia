-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.ex_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:43.956256+00:00
-- url     : https://prove2.me/submissions/323bb978-e8f3-4831-8d1d-65729f5fcfaa

import Mathlib
import Definitions.hex_e5.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CommRingSections_FirstChernClassLaws
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
open FunctorialResolution.Blowup
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
variable {R : Type} [CommRing R]
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution {Z W : Sch R} (π : W ⟶ XX Z) : exI π ≫ π = exG π ≫ dg Z := Over.OverMorphism.ext pullback.condition
end UpperTheory.Gal.KunnethLefschetz.G
