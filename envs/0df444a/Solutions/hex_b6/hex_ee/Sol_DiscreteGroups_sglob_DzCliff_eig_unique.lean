-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.eig_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:11:45.618436+00:00
-- url     : https://prove2.me/submissions/6272fe62-b673-47bd-9d63-00e3a6c15b5f

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace DiscreteGroups.sglob.DzCliff
theorem _root_.solution {f : End ℂ V} {u : V} (hu : u ≠ 0) {a b : ℂ} (ha : f u = a • u) (hb : f u = b • u) : a = b :=
  smul_left_injective ℂ hu (ha.symm.trans hb)
end DiscreteGroups.sglob.DzCliff
