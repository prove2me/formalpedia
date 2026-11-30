-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.integral_poly_linear_map_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:54:20.481336+00:00
-- url     : https://prove2.me/submissions/cfc5385e-fe05-48f2-b753-7dd0d5807949

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_5d.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_coeff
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
theorem _root_.solution {σ : Type} (u : MvPolynomial σ (KK O) →ₗ[KK O] MvPolynomial σ (KK O))
    (h : ∀ m, u (monomial m 1) ∈ IntPol O σ) (F : MvPolynomial σ (KK O)) (hF : F ∈ IntPol O σ) :
    u F ∈ IntPol O σ := by
  choose g hg using (mem_integral_poly_iff_coeff F).1 hF
  rw [← F.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have e : monomial m (F.coeff m) = (algebraMap O (KK O) (g m)) • monomial m (1 : KK O) := by
    rw [smul_monomial, smul_eq_mul, mul_one, hg]
  rw [e, map_smul, algebraMap_smul]
  exact Submodule.smul_mem _ _ (h m)
end Formalism.MainNotions.G.GLWeightTheory
