-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.ConjPl.inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:19:52.262749+00:00
-- url     : https://prove2.me/submissions/76b43863-2a7a-405d-94da-7feeab6302c2

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_36.hex_f3.Thm_P2M_Formalism_MainNotions_ExistsIdealDenominator_exists_conj__35e0660c984a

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
namespace Formalism.MainNotions.ExistsIdealDenominator
namespace ConjPl
theorem _root_.solution {P P' P'' : HeightOneSpectrum (𝓞 D.host.E)} (h : ConjPl D P P') (h' : ConjPl D P'' P') :
    P = P'' := by
  apply HeightOneSpectrum.ext
  ext x
  obtain ⟨y, hy⟩ := exists_conj' D x
  rw [h x y hy, h' x y hy]
end ConjPl
end Formalism.MainNotions.ExistsIdealDenominator
