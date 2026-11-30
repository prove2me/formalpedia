-- Prove2me | solution 1 for GlobalTheory.T.exists_bd_of_vbd_eq_of_oneTerm_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:24:15.432937+00:00
-- url     : https://prove2.me/submissions/cf14c8de-4c65-4a4d-846f-854b8b30cbe4

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle
import Theorems.hex_1b.hex_20.Thm_GlobalTheory_SeqCx_OneTermEnd_bd_single_one
import Theorems.hex_ab.hex_dd.Thm_GlobalTheory_SeqCx_OneTermEnd_lc_single_one
import Theorems.hex_a4.hex_c4.Thm_GlobalTheory_SeqCx_OneTermEnd_slicePr_mapDomain
import Theorems.hex_a3.hex_85.Thm_GlobalTheory_SeqCx_OneTermEnd_slicePr_hbd
import Theorems.hex_ca.hex_90.Thm_GlobalTheory_SeqCx_OneTermEnd_slicePr_mem
import Theorems.hex_a5.hex_b1.Thm_GlobalTheory_SeqCx_OneTermEnd_vbd_eq
import Theorems.hex_d7.hex_64.Thm_GlobalTheory_SeqCx_OneTermEnd_sum_slicePr
import Theorems.hex_0e.hex_af.Thm_GlobalTheory_SeqCx_OneTermEnd_exists_sum_bd
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SeqCx_OneTermEnd_bd_of_oneTerm_cycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SeqCx
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V W : Type) (D : Set (List V × List W)) (F : Set (List V)) (p : ℕ), (∀ u : W, (∃ l, (l, [u]) ∈ D) → ∀ c ∈ chains {l | (l, [u]) ∈ D} p, bd V c = 0 → ∃ b ∈ chains F (p + 1), bd V b = c) → ∀ z ∈ chains2 D p 1, hbd V W z = 0 → ∀ c : List V →₀ ℤ, vbd V W z = Finsupp.mapDomain (fun l => (l, ([] : List W))) c → ∃ b ∈ chains F (p + 1), bd V b = c := by
  first
  | exact @GlobalTheory.SeqCx.OneTermEnd.bd_of_oneTerm_cycle
  | exact @GlobalTheory.SeqCx.OneTermEnd.exists_sum_bd
  | exact @GlobalTheory.SeqCx.OneTermEnd.sum_slicePr
  | exact @GlobalTheory.SeqCx.OneTermEnd.vbd_eq
  | exact @GlobalTheory.SeqCx.OneTermEnd.slicePr_mem
  | exact @GlobalTheory.SeqCx.OneTermEnd.slicePr_hbd
  | exact @GlobalTheory.SeqCx.OneTermEnd.slicePr_mapDomain
  | exact @GlobalTheory.SeqCx.OneTermEnd.lc_single_one
  | exact @GlobalTheory.SeqCx.OneTermEnd.bd_single_one
end _root_.GlobalTheory.T
