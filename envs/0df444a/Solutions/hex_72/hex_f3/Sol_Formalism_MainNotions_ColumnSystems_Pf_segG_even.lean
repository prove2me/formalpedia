-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segG_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:46:42.368133+00:00
-- url     : https://prove2.me/submissions/7028f8c9-4abf-4732-9812-cda75245587f

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases
import Theorems.hex_18.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_start_mem
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hn : Even n') (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Even (segG TT j) := by
  have h1 := (start_mem TT j).2
  have h2 := (next_mem TT j).2
  rw [Nat.even_iff] at h1 h2 hn
  unfold segG
  split_ifs with h
  · exact Nat.even_iff.2 hn
  · rw [Nat.even_iff]
    rcases cd_cases (segStart TT j) (segNext TT j) with ⟨h', e⟩ | ⟨h', e⟩ <;> rw [e] <;> omega
end Formalism.MainNotions.ColumnSystems.Pf
