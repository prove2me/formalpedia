-- Prove2me | solution 1 for WeakCosmicCensorship.christoffel_symm
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T09:19:04.496963+00:00
-- url     : https://prove2.me/submissions/01b937b3-5154-43cc-ba01-3a41840b29e5

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
theorem solution (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd i (fun z => g z d j) x = pd i (fun z => g z j d) x := by
    congr 1
    funext z
    exact hsym z d j
  have h2 : pd j (fun z => g z i d) x = pd j (fun z => g z d i) x := by
    congr 1
    funext z
    exact hsym z i d
  have h3 : pd d (fun z => g z i j) x = pd d (fun z => g z j i) x := by
    congr 1
    funext z
    exact hsym z i j
  rw [h1, h2, h3]
  ring
