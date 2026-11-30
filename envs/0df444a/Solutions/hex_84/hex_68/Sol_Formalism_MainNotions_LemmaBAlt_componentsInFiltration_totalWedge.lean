-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.componentsInFiltration_totalWedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:53.795688+00:00
-- url     : https://prove2.me/submissions/4b47fdc4-8b14-4d04-826f-a523262bf4fe

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_6a.hex_80.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_wedge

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
theorem _root_.solution {s : ℤ} {K : Finset (Fin n) → Q} (v : Fin n → Q) (hv : ∀ m, v m ∈ Fl.F 0) (h : ComponentsInFiltration Fl s K) :
    ComponentsInFiltration Fl s (totalWedge v K) := by
  intro J
  unfold totalWedge
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine (Fl.F s).sum_mem fun m _ => ?_
  have := Fl.mul_mem (hv m) (components_in_filtration_wedge Fl h m J)
  rw [zero_add] at this
  exact this
end Formalism.MainNotions.LemmaBAlt
