-- Prove2me | solution 1 for QuantumEpigenetics.T34_mitotic_saddle_node_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:03:42.93304+00:00
-- url     : https://prove2.me/submissions/e96c8154-a475-47b2-9694-dde0a031d1de

import Mathlib.Tactic

theorem solution (p p0 D : Int) (hsym : p + p0 = D) : p * p0 = (D - p) * (D - p0) := by subst hsym; ring
