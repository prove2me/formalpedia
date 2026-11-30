-- Prove2me | solution 1 for N4Code.same_parity_3m2_6_5p_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:15.280584+00:00
-- url     : https://prove2.me/submissions/748ccf83-a60c-47aa-99cf-a79eb53be141

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : 2 ≤ n3)
    (h : SameParity n3 (n5 + 1) n6) :
    SameParity (n3 - 2) n6 (n5 + 1) := by
  rcases h with ⟨h35p, h5p6⟩
  have h6p2 : Even (n6 + 2) ↔ Even n6 := by
    constructor
    · intro he
      rcases he with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by omega
      refine ⟨q - 1, ?_⟩
      omega
    · intro he
      rcases he with ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      omega
  have h3m2 : Even (n3 - 2) ↔ Even n3 := by
    constructor
    · intro he
      rcases he with ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      omega
    · intro he
      rcases he with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by omega
      refine ⟨q - 1, ?_⟩
      omega
  have h36 : Even n3 ↔ Even n6 := h35p.trans h5p6
  constructor
  · exact h3m2.trans h36
  · exact h36.symm.trans h35p
end N4Code
