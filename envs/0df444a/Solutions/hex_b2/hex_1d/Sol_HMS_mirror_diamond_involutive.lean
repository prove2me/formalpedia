-- Prove2me | solution 1 for HMS.mirror_diamond_involutive
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:30:12.533548+00:00
-- url     : https://prove2.me/submissions/efb728fa-e7e7-4c25-b8bc-c8d5898c12c2

import Definitions.hex_43.hex_2e.Def_HMS
import Mathlib
import Mathlib.Tactic

/-!
The mirror relation is symmetric at the diamond level: applying the mirror exchange
twice returns the original Hodge numbers within the diamond — "Mirror symmetry
translates the dimension number of the (p, q)-th differential form hp,q for the
original manifold into hn-p,q of that for the counter pair manifold", and translating
back recovers hp,q since n − (n − p) = p for p ≤ n.  This is the sense in which the
mirror pairing is symmetric: "M and W correspond to A- and B-model in string theory".
-/

namespace HMS

theorem _root_.solution (n : ℕ) (h : ℕ → ℕ → ℕ) (p q : ℕ)
    (hp : p ≤ n) (hq : q ≤ n) :
    HMS.mirrorDiamond n (HMS.mirrorDiamond n h) p q = h p q  := by
  intros
  unfold mirrorDiamond
  grind


end HMS
