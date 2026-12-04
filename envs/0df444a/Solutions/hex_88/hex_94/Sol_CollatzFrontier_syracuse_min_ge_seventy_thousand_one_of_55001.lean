-- Prove2me | solution 1 for CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:50:20.847746+00:00
-- url     : https://prove2.me/submissions/0b9a7ab2-2b93-43f9-a317-31535dd1da27

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Theorems.hex_a1.hex_3f.Thm_CollatzFrontier_syracuse_min_ge_seventy_thousand_one_of_55001_b
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace CollatzFrontier
/- If m ≥ 55001 is the minimum of a nontrivial Syracuse cycle then m ≥ 70001: a finite kernel decision excludes candidates 3 mod 4 in 55001..70000. -/
theorem _root_.solution (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hbase : 55001 ≤ m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 70001 ≤ m := by
  first
  | exact (CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001_b m p hm hmne hmodd hbase (fun i => (hmin i)))
  | (intros; exact (CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001_b m p hm hmne hmodd hbase (fun i => (hmin i))))
  | (apply CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001_b <;> first | assumption | infer_instance)
end CollatzFrontier
