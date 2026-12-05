-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.castT_rfl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:26:39.206784+00:00
-- url     : https://prove2.me/submissions/42600d58-6f21-4347-90eb-7fbfa23fbed2

import Definitions.hex_0b.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_CupK
import Definitions.hex_03.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_CastTRfl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution {M : Model l K} {i : ℕ} (x : M.T i) : castT rfl x = x := rfl
