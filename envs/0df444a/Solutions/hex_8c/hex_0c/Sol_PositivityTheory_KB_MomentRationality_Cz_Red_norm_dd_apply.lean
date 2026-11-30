-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.norm_dd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:21.284454+00:00
-- url     : https://prove2.me/submissions/4dcce65d-ace8-4467-bc12-c985864c80c9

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
theorem _root_.solution {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (j : Fin N) :
    ‖(if (j : ℕ) = 0 then c else 1 : ℂ)‖ = 1 := by
  split_ifs <;> simp [hc]
end PositivityTheory.KB.MomentRationality.Cz.Red
