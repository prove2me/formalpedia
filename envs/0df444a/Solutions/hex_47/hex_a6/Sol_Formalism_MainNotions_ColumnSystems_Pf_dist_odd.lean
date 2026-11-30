-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dist_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:00:35.240493+00:00
-- url     : https://prove2.me/submissions/2fb640ec-9d1a-489e-a6a1-75aae3aafa71

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases
import Theorems.hex_18.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_start_mem
import Theorems.hex_89.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_get_spec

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
theorem _root_.solution (hn : Even n') (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    Odd ((segDists TT j).get i) := by
  obtain ⟨s, hs, hd⟩ := get_spec TT j i
  rw [← hd]
  have he := (start_mem TT j).2
  have ho := hs.2.1
  rw [Nat.even_iff] at he ho hn
  rw [Nat.odd_iff]
  rcases cd_cases (segStart TT j) s with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> omega
end Formalism.MainNotions.ColumnSystems.Pf
