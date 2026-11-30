-- Prove2me | solution 1 for P2M_segment__idem_e922dad3abb7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:52:28.257654+00:00
-- url     : https://prove2.me/submissions/63764251-7216-488f-923c-c5197a99d645

import Definitions.hex_b3.hex_d9.Def_AutomataTheory_Sequences_Basic
import Definitions.hex_7a.hex_c4.Def_AutomataTheory_Sequences_Segments
import Theorems.hex_69.hex_cf.Thm_segment_idem
import Theorems.hex_e6.hex_75.Thm_base_zero_strict_mono

set_option autoImplicit true
open Function Set
variable {φ : ℕ → ℕ}
theorem _root_.solution (hm : StrictMono φ) (k : ℕ) :
    Segment' φ (φ k) = k := by
  simp [Segment']
  exact segment_idem (base_zero_strict_mono hm) k
