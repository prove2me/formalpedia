-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.coeffQm_monic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:26:19.67564+00:00
-- url     : https://prove2.me/submissions/ddb8cf92-3183-4f96-aff9-dd7e53cd5a49

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_44.hex_27.Thm_MetricGraphVertexZetaSharp_binomNat_self

open MetricGraphVertexZetaSharp

theorem solution (m : Nat) (hm : m >= 2) :
    coeffQm m (m - 2) = 1 := by
  unfold coeffQm
  have h0 : m - (m - 2) - 2 = 0 := by omega
  have h1 : 2 * m - (m - 2) - 3 = m - 1 := by omega
  rw [h0]
  simp only [coeffQmAux, h1]
  exact binomNat_self (m - 1)
