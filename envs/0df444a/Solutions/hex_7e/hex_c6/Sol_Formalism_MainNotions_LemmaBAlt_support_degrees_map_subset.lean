-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.support_degrees_map_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:50.889233+00:00
-- url     : https://prove2.me/submissions/8375e143-47a7-4fc7-b1fb-bcda08e8fcd6

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_04.hex_f8.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_map
import Theorems.hex_97.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_mem_support_degrees_iff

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
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type*} {n : ℕ}
    (LL : Letters ι) (S : Set ι) (j : Fin n) (G : MvPolynomial (ι × Fin n) R) :
    sDegs LL S j (MvPolynomial.map φ G) ⊆ sDegs LL S j G := by
  intro k hk
  rw [mem_support_degrees_iff] at hk ⊢
  obtain ⟨m, hm⟩ := hk
  refine ⟨m, fun h0 => hm ?_⟩
  rw [twist_substitution_map, MvPolynomial.coeff_map]
  unfold laurentBaseChange
  rw [AddMonoidAlgebra.coeff_mapRingHom, h0, map_zero]
end Formalism.MainNotions.LemmaBAlt
