-- Prove2me | solution 2 for P2M_ReciprocityTheory_Coh_cont_cons__f1a3f8bb1a53
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:41.954489+00:00
-- url     : https://prove2.me/submissions/94e9f4c3-7888-43ba-ac53-a3f5a20b3b92

import Mathlib
import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_32.hex_d4.Def_ReciprocityTheory_GroupCohomology_HomogExistsStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_b4.hex_95.Def_ReciprocityTheory_GroupCohomology_PrismOpZeroEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Function
universe u
variable {V X Y : Type u} [AddCommGroup V]
theorem solution {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {m : ℕ} (f : S → Y)
    (g : S → Fin m → Y) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s => (Fin.cons (f s) (g s) : Fin (m + 1) → Y) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
