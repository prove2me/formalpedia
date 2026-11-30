-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.ConjPl.ne_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:01:52.042989+00:00
-- url     : https://prove2.me/submissions/01dc2c25-4a65-467f-b88f-2fd8b0017b0a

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
theorem _root_.solution {P P' : HeightOneSpectrum (𝓞 D.host.E)} (h : ConjPl D P P')
    (hP : IsSplitPl D.host P) : P ≠ P' := by
  rintro rfl
  obtain ⟨x, hx, hy⟩ := hP
  obtain ⟨y, hxy⟩ := exists_conj' D x
  exact hy y hxy ((h x y hxy).1 hx)
end ConjPl
end Formalism.MainNotions.ExistsIdealDenominator
