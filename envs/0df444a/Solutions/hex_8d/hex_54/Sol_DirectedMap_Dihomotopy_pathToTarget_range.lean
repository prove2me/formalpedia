-- Prove2me | solution 1 for DirectedMap.Dihomotopy.pathToTarget_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:55:06.403143+00:00
-- url     : https://prove2.me/submissions/9b1fb019-6f17-4ac7-89f3-f4f8cf714a07

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Theorems.hex_d3.hex_c8.Thm_DirectedMap_Dihomotopy_pathToTarget_apply
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)
namespace DirectedMap.Dihomotopy
theorem _root_.solution : Set.range (PathToTarget γ) = Set.range γ := by
  ext z
  constructor
  · rintro ⟨t, ht⟩
    use max t.1 t.2
    rw [←ht]
    exact (pathToTarget_apply γ t.1 t.2).symm
  · rintro ⟨t, ht⟩
    use (t, t)
    rw [←ht, pathToTarget_apply]
    exact congr_arg γ (max_self t)
end DirectedMap.Dihomotopy
