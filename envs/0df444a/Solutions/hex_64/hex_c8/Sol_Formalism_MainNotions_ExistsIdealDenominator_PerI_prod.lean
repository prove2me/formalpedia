-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.PerI.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:39:28.055256+00:00
-- url     : https://prove2.me/submissions/9e7e7669-4766-4334-861a-1645d5e9194f

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
variable {E L V : Type} [Field E] [NumberField E] [AddCommGroup L] [Module (𝓞 E) L]
namespace Formalism.MainNotions.ExistsIdealDenominator
namespace PerI
theorem _root_.solution {ι : Type} [CommMonoid V] {I : Ideal (𝓞 E)} (s : Finset ι) (f : ι → L → V)
    (h : ∀ i ∈ s, PerI I (f i)) : PerI I (fun x => ∏ i ∈ s, f i x) :=
  fun x y hy => Finset.prod_congr rfl fun i hi => h i hi x y hy
end PerI
end Formalism.MainNotions.ExistsIdealDenominator
