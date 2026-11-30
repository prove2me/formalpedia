-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.components_in_filtration_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:05.90684+00:00
-- url     : https://prove2.me/submissions/9e8777ad-3102-4380-8c4d-936c7ebfeaba

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_35.hex_e6.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_contraction_single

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
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {s : ℤ} {K : Finset (Fin n) → Q} (u : Fin n → Q) (hu : ∀ m, u m ∈ Fl.F 0) (h : ComponentsInFiltration Fl s K) :
    ComponentsInFiltration Fl s (totalContraction u K) := by
  intro J
  unfold totalContraction
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine (Fl.F s).sum_mem fun m _ => ?_
  have := Fl.mul_mem (hu m) (components_in_filtration_contraction_single Fl h m J)
  rw [zero_add] at this
  exact this
end Formalism.MainNotions.LemmaBAlt
