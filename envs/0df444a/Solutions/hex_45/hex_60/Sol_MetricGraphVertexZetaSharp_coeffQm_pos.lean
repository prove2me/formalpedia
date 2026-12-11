-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.coeffQm_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:26:03.097622+00:00
-- url     : https://prove2.me/submissions/c6903c9c-01c7-4e27-8f2a-7605960478f6

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_61.hex_f9.Thm_MetricGraphVertexZetaSharp_binomNat_ge_one

open MetricGraphVertexZetaSharp

theorem solution (m k : Nat) (hm : m >= 2) (hk : k <= m - 2) :
    coeffQm m k >= 1 := by
  unfold coeffQm
  have hbase : ∀ r : Nat, coeffQmAux m k r >= binomNat (2 * m - k - 3) (m - 1) := by
    intro r
    induction r with
    | zero => exact Nat.le_refl _
    | succ r' ih =>
      simp only [coeffQmAux]
      omega
  have h1 : coeffQmAux m k (m - k - 2) >= binomNat (2 * m - k - 3) (m - 1) := hbase (m - k - 2)
  have h2 : binomNat (2 * m - k - 3) (m - 1) >= 1 := binomNat_ge_one _ _ (by omega)
  omega
