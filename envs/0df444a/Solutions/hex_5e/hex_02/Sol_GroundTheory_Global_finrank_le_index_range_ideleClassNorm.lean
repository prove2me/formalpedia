-- Prove2me | solution 1 for GroundTheory.Global.finrank_le_index_range_ideleClassNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:23:59.839037+00:00
-- url     : https://prove2.me/submissions/95b94eaa-3924-4038-ad97-b59e6313399d

import Mathlib
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Theorems.hex_a0.hex_c7.Thm_GroundTheory_Global_index_range_ideleClassNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution [IsCyclic Gal(L/K)] :
    finrank K L ≤ (ideleClassNorm K L).range.index ∧ (ideleClassNorm K L).range.index ≠ 0 := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨h, hpos⟩ := index_range_ideleClassNorm σ hσ
  rw [h]
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hpos),
    mul_ne_zero Module.finrank_pos.ne' hpos⟩
end GroundTheory.Global
