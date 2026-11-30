-- Prove2me | solution 1 for GlobalTheory.RowCut.sel_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:57.282602+00:00
-- url     : https://prove2.me/submissions/0e3fca4d-0edd-429d-a9e1-cec8f6cbd06d

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
import Theorems.hex_0e.hex_e7.Thm_GlobalTheory_RowCut_isTop_sel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
namespace GlobalTheory.RowCut
theorem _root_.solution {X : Matrix (Fin (n + 1)) (Fin (m + 1)) k} (hX : X 0 ≠ 0) : X 0 (sel X) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hX
  intro h
  have h1 := isTop_sel X j
  rw [h, map_zero] at h1
  exact hj ((valuation k).zero_iff.1 (le_antisymm h1 zero_le'))
end GlobalTheory.RowCut
