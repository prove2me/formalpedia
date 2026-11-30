-- Prove2me | solution 1 for Formalism.GM.FockB.e_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T21:26:37.188798+00:00
-- url     : https://prove2.me/submissions/93cf61ce-86d8-4c7e-940a-ab2532a2633b

import Definitions.hex_a0.hex_02.Def_Formalism_MahlerMeasure_LevelLattice
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_2d.hex_b9.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelDecomp
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FockB
open MvPolynomial Finset
variable {k σ : Type} [Field k] {r : ℕ}
variable {w e : Fin r → σ} {zv sv : σ}
namespace Formalism.GM.FockB
theorem _root_.solution (c : Fin r) : e c ∈ V w e zv sv := Set.mem_union_left _ (Set.mem_union_right _ ⟨c, rfl⟩)
end Formalism.GM.FockB
