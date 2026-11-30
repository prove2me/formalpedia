-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:17.783053+00:00
-- url     : https://prove2.me/submissions/ac77bb6c-9ac6-442d-835f-444c2bafa2b5

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red
namespace PositivityTheory.KB.MomentRationality.Cz.Red
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) {d : ℂ} (hd : d ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ z ^ N * d = 1 := by
  refine ⟨d⁻¹ ^ ((N : ℂ)⁻¹), ?_, ?_⟩
  · intro h
    have := Complex.cpow_nat_inv_pow d⁻¹ hN
    rw [h, zero_pow hN] at this
    exact inv_ne_zero hd this.symm
  · rw [Complex.cpow_nat_inv_pow _ hN, inv_mul_cancel₀ hd]
end PositivityTheory.KB.MomentRationality.Cz.Red
