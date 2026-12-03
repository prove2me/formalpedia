-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O_hist_eq_list
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:23.86545+00:00
-- url     : https://prove2.me/submissions/a5b6eaf3-5f9d-45cc-b9d8-53388ff76ff0

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2

private theorem hist_snd_eq_one {R : Type*} [CommRing R] {W T m : ℕ}
    (C : QHNet R W T m) {p : ℕ × ℕ} (hp : p ∈ C.hist) : p.2 = 1 := by
  change p ∈ C.widths.map (fun w => (w, 1)) at hp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
  rfl

theorem solution : ¬ (net0O.hist = oppbankHist) := by
  intro h
  have hm : (1, 221936407) ∈ net0O.hist := by
    rw [h]
    change (1, 221936407) ∈ (1, 221936407) :: _
    exact List.mem_cons_self
  have hc : (221936407 : ℕ) = 1 := hist_snd_eq_one net0O hm
  norm_num at hc
