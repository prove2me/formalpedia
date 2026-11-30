-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.laurent_power_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:10.028628+00:00
-- url     : https://prove2.me/submissions/91025236-d02d-4494-93fd-3f7ca72df404

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_2d.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_T_mem_laurentFiltration
import Theorems.hex_82.hex_f4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_C_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (e k : ℤ) : laurentPower N n k ∈ (laurentDegreeFiltration N n e).F (e * k) :=
  flt_C_mem (T_mem_laurentFiltration e k)
end Formalism.MainNotions.LemmaBAlt
