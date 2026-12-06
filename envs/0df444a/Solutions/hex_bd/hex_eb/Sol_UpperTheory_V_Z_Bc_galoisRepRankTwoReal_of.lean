-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.galoisRepRankTwoReal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:54.34848+00:00
-- url     : https://prove2.me/submissions/f9ea43be-d93f-4183-9c03-12b2c244ae05

import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (h : GaloisRepReal) : GaloisRepRankTwoReal := fun F Ω _ _ _ _ _ _ l _ ι a _ => h F Ω l ι a
end UpperTheory.V.Z.Bc
