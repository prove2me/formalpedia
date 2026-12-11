-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.coeffQm_subleading
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:26:36.123899+00:00
-- url     : https://prove2.me/submissions/c01a5b8f-e8d7-4057-b794-d5e73f1d5bdf

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_44.hex_27.Thm_MetricGraphVertexZetaSharp_binomNat_self
import Theorems.hex_aa.hex_99.Thm_MetricGraphVertexZetaSharp_binomNat_succ_self

open MetricGraphVertexZetaSharp

theorem solution (m : Nat) (hm : m >= 3) :
    coeffQm m (m - 3) = m + 2 := by
  unfold coeffQm
  have h0 : m - (m - 3) - 2 = 1 := by omega
  have h1 : 2 * m - (m - 3) - 3 = (m - 1) + 1 := by omega
  have h2 : 2 * m - (m - 3) - 3 - 1 = m - 1 := by omega
  rw [h0]
  have hunf : coeffQmAux m (m - 3) 1 =
      2 * binomNat (2 * m - (m - 3) - 3 - 1) (m - 1) + binomNat (2 * m - (m - 3) - 3) (m - 1) := rfl
  rw [hunf, h2, h1, binomNat_self (m - 1), binomNat_succ_self (m - 1)]
  omega
