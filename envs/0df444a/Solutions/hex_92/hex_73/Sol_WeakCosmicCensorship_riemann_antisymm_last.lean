-- Prove2me | solution 1 for WeakCosmicCensorship.riemann_antisymm_last
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T00:38:21.975762+00:00
-- url     : https://prove2.me/submissions/4204f22b-2d89-4527-86f1-94fea5f3cb79

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

theorem solution  (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring
