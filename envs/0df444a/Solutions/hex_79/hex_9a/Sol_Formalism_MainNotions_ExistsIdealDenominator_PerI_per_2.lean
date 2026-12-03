-- Prove2me | solution 2 for Formalism.MainNotions.ExistsIdealDenominator.PerI.per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:04:06.098441+00:00
-- url     : https://prove2.me/submissions/1ac29ad8-16eb-4190-9cf1-4c092ffb0f65

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_07.hex_32.Thm_Formalism_MainNotions_ExistsIdealDenominator_natCast_smul_eq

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
theorem _root_.solution {I : Ideal (𝓞 E)} {φ : L → V} (h : PerI I φ) {N : ℕ} (hN : (N : 𝓞 E) ∈ I) : Per N φ := by
  intro x z
  apply h
  rw [← natCast_smul_eq (E := E)]
  exact Submodule.smul_mem_smul hN trivial
end PerI
end Formalism.MainNotions.ExistsIdealDenominator
