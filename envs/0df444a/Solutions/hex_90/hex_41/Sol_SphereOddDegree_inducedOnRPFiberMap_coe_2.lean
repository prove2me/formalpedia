-- Prove2me | solution 2 for SphereOddDegree.inducedOnRPFiberMap_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.088373+00:00
-- url     : https://prove2.me/submissions/58f86bfb-ef61-4e1e-9195-3fb628b5415b

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
theorem solution (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {q : RP n} (e : proj n ⁻¹' {q}) :
    (inducedOnRPFiberMap n f hf e : Sphere n) = f e.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Sphere; first | rfl | simp_all | ring | omega | grind | aesop)
