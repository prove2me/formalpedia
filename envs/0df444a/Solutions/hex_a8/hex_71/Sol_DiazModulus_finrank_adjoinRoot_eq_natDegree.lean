-- Prove2me | solution 1 for DiazModulus.finrank_adjoinRoot_eq_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:37:52.131939+00:00
-- url     : https://prove2.me/submissions/0dd00341-9a2f-414e-99fa-95cec01c0e63

import Mathlib

open Polynomial

namespace DiazModulus

/-- `dim k[X]/(w) = deg w` (via `AdjoinRoot.powerBasis`). -/
theorem finrank_adjoinRoot_eq_natDegree {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    Module.finrank k (AdjoinRoot w) = w.natDegree := by
  rw [(AdjoinRoot.powerBasis hw).finrank, AdjoinRoot.powerBasis_dim]

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    Module.finrank k (AdjoinRoot w) = w.natDegree :=
  DiazModulus.finrank_adjoinRoot_eq_natDegree w hw
