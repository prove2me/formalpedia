-- Prove2me | solution 2 for IntMul.Kappa.R8.Bit.Oppbank.net0O_hist_eq_list
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:05.897175+00:00
-- url     : https://prove2.me/submissions/f5ef3847-77a7-407c-b893-d545534b546b

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2

theorem solution : ¬ (net0O.hist = oppbankHist) := by
  intro h
  have hmem : ((1, 221936407) : ℕ × ℕ) ∈ net0O.hist := by
    rw [h]
    exact List.mem_cons_self
  change ((1, 221936407) : ℕ × ℕ) ∈
    List.map (fun w : ℕ => (w, 1)) net0O.widths at hmem
  obtain ⟨w, _, hpair⟩ := List.mem_map.mp hmem
  have hcount : (1 : ℕ) = 221936407 := congrArg Prod.snd hpair
  exact (by decide : (1 : ℕ) ≠ 221936407) hcount
