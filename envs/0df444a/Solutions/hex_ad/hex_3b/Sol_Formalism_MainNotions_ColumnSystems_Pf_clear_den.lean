-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.clear_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:48.121119+00:00
-- url     : https://prove2.me/submissions/fe79459b-b0ad-4174-8fac-07fb21fff69e

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
  {Lt : Letters (Fin N)} {B : Fin N → ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {σ : Type} (F : MvPolynomial σ (KK O)) :
    ∃ (d : O) (G : MvPolynomial σ O), d ≠ 0 ∧ MvPolynomial.map (algebraMap O (KK O)) G = d • F := by
  classical
  obtain ⟨sd, hsd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
    (F.support.image fun m => F.coeff m)
  have hc : ∀ m, ∃ y : O, m ∈ F.support → algebraMap O (KK O) y = (sd : O) • F.coeff m := by
    intro m
    by_cases hm : m ∈ F.support
    · obtain ⟨y, hy⟩ := hsd _ (Finset.mem_image_of_mem _ hm)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose g hg using hc
  refine ⟨sd, ∑ m ∈ F.support, monomial m (g m), nonZeroDivisors.coe_ne_zero sd, ?_⟩
  conv_rhs => rw [F.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_monomial, smul_monomial, hg m hm]
end Formalism.MainNotions.ColumnSystems.Pf
