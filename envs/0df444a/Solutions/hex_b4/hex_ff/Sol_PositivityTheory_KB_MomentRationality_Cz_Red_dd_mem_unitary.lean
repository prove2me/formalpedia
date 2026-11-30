-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.dd_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:12.997838+00:00
-- url     : https://prove2.me/submissions/1d3e026c-1726-4dfe-adf3-ddeb72dbf13a

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary
import Theorems.hex_63.hex_d3.Thm_PositivityTheory_KB_MomentRationality_Cz_Red_star_dd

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
theorem _root_.solution (N : ℕ) {c : ℂ} (hc : c ∈ unitary ℂ) : dd N c ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff, star_dd, dd_mul, Unitary.mul_star_self_of_mem hc, dd_one]
end PositivityTheory.KB.MomentRationality.Cz.Red
