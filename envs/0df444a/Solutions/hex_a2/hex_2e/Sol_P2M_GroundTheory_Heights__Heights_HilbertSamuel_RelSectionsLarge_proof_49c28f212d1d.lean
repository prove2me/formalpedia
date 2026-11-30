-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_proof_49c28f212d1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:43:28.244526+00:00
-- url     : https://prove2.me/submissions/aebc178a-e29b-4d1c-94db-e71844ffe3e2

import Mathlib
import Definitions.hex_ab.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSectionsLarge
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_b9.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelOneStep
import Definitions.hex_08.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelSectionsLarge
import Theorems.hex_0c.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_chartMonomial_mem_relSecM_c1dad439fb60
import Theorems.hex_17.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f
import Theorems.hex_d2.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_relSecM_1674c5b99505


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelSectionsLarge
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RelSectionsLarge
theorem _root_.solution (hC : RelChartPoly.Statement) (hO : RelOneStep.Statement) : RelSectionsLarge.Statement := by
  classical
  intro K _ ι _ Ω _ R hR y hy
  choose c0 hc0 using hy
  obtain ⟨n₁, hn₁⟩ := hO K ι Ω R hR y c0 hc0
  refine ⟨n₁, fun b hb s hs => ?_⟩
  obtain ⟨N, hN⟩ := hC K ι Ω R y c0 _ (hs c0 hc0)
  have hform := mul_mem_relSecM R y hN (chartMonomial_mem_relSecM R y c0 b)
  refine descend R y c0 n₁ hn₁ (∑ _k : K, N) (fun _ => N) rfl b hb s hs ?_
  rw [add_comm]
  convert hform using 1
  have hcancel : (∏ k, y ⟨k, c0 k⟩ ^ (-(((1 : ℕ) : ℤ) * (b k : ℤ)))) * ∏ k, y ⟨k, c0 k⟩ ^ b k = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Nat.cast_one, one_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (hc0 k))]
  rw [← Finset.prod_pow]
  linear_combination (-(s * ∏ k, y ⟨k, c0 k⟩ ^ N)) * hcancel
end GroundTheory.Heights₂.Heights.HilbertSamuel.RelSectionsLarge
