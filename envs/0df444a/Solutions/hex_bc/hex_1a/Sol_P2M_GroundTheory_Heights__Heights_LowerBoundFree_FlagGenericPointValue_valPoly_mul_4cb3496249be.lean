-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_mul_4cb3496249be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:09:12.286032+00:00
-- url     : https://prove2.me/submissions/cd01af4e-5420-4891-8c2e-8062c1112451

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
import Theorems.hex_a1.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_sum_a1a49cb86d2a
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
theorem _root_.solution {A A' : MvPolynomial σ Ω} {B B' : MvPolynomial σ ℂ} (h : ValPoly y z A B)
    (h' : ValPoly y z A' B') : ValPoly y z (A * A') (B * B') := fun μ => by
  classical
  rw [coeff_mul, coeff_mul]
  exact isValueAt_sum _ fun p _ => isValueAt_mul (h p.1) (h' p.2)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
