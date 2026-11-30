-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.support_degree_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:11:49.576426+00:00
-- url     : https://prove2.me/submissions/02a67c8c-105e-40b5-8965-9431af76a055

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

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
variable {n : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {P : Type*} [CommRing P] (x : Fin n → P) {K : Finset (Fin n) → P} {d : ℕ}
    (h : SupportDegree (d + 1) K) : SupportDegree d (contrR x K) := by
  intro J hJ
  unfold contrR
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' : m ∉ J := (Finset.mem_sdiff.1 hm).2
  rw [h (insert m J) (by rw [Finset.card_insert_of_notMem hm']; omega), mul_zero]
end Formalism.MainNotions.LemmaBAlt
