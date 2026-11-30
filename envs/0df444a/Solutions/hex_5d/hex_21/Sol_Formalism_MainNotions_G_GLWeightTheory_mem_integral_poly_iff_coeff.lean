-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mem_integral_poly_iff_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:27.287184+00:00
-- url     : https://prove2.me/submissions/790cfb2e-61ea-450f-8521-7f65839be1cd

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_b2.hex_ea.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {σ : Type} (F : MvPolynomial σ (KK O)) :
    F ∈ IntPol O σ ↔ ∀ m, ∃ o : O, F.coeff m = algebraMap O (KK O) o := by
  rw [mem_integral_poly_iff_map]
  constructor
  · rintro ⟨F0, rfl⟩ m
    exact ⟨F0.coeff m, coeff_map _ _ _⟩
  · intro h
    choose g hg using h
    refine ⟨∑ m ∈ F.support, monomial m (g m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← F.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_monomial, hg]
end Formalism.MainNotions.G.GLWeightTheory
