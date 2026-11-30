-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.ratios_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:03:27.088995+00:00
-- url     : https://prove2.me/submissions/76b2ffea-716c-456e-944e-0b818a45ca0a

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_8b.hex_f5.Thm_GlobalTheory_HodgeDomain_nsq_pos
import Theorems.hex_10.hex_e1.Thm_GlobalTheory_HodgeDomain_exists_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]
variable {h h0 : ι → Matrix n n ℂ}
namespace GlobalTheory.HodgeDomain
theorem _root_.solution (hh : ∀ τ, (h τ).PosDef) (hh0 : ∀ τ, (h0 τ).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ ratios h h0, a ≤ t ∧ t ≤ b := by
  obtain ⟨a1, b1, ha1, hb1, H1⟩ := exists_bounds hh
  obtain ⟨a0, b0, ha0, hb0, H0⟩ := exists_bounds hh0
  refine ⟨a1 / b0, b1 / a0, div_pos ha1 hb0, ?_⟩
  rintro t ⟨v, hv, rfl⟩
  have hp0 : 0 < nsq h0 v := nsq_pos hh0 hv
  obtain ⟨l1, u1⟩ := H1 v
  obtain ⟨l0, u0⟩ := H0 v
  constructor
  · rw [div_le_div_iff₀ hb0 hp0]
    nlinarith [mul_le_mul_of_nonneg_left u0 ha1.le, mul_le_mul_of_nonneg_left l1 hb0.le]
  · rw [div_le_div_iff₀ hp0 ha0]
    nlinarith [mul_le_mul_of_nonneg_left u1 ha0.le, mul_le_mul_of_nonneg_left l0 hb1.le]
end GlobalTheory.HodgeDomain
