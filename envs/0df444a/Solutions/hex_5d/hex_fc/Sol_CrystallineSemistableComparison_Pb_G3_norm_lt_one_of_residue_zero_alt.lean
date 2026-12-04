-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.norm_lt_one_of_residue_zero_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:40.027417+00:00
-- url     : https://prove2.me/submissions/da7d1378-4613-4672-8726-ba2595fef041

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) (y : OK l K) (hy : r.ρ y = 0) : ‖((y : K) : PadicAlgCl l)‖ < 1 := by
  have h1 : ‖((y : K) : PadicAlgCl l)‖ ≤ 1 := mem_normInteger.1 y.2
  refine lt_of_le_of_ne h1 fun he => ?_
  have hz : ((y : K) : PadicAlgCl l) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he; exact zero_ne_one he
  have hyK : (y : K) ≠ 0 := fun h => hz (by rw [h]; rfl)
  have hw : ((y : K)⁻¹ : K) ∈ OK l K := by
    show ‖(((y : K)⁻¹ : K) : PadicAlgCl l)‖ ≤ 1
    rw [IntermediateField.coe_inv, norm_inv, he, inv_one]
  have hmul : (y * ⟨_, hw⟩ : OK l K) = 1 := Subtype.ext (mul_inv_cancel₀ hyK)
  have := congrArg r.ρ hmul
  rw [map_mul, hy, zero_mul, map_one] at this
  exact zero_ne_one this
end CrystallineSemistableComparison.Pb.G3
