-- Prove2me | solution 1 for Formalism.GM.FockB.zv_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T22:21:27.361427+00:00
-- url     : https://prove2.me/submissions/57d4a1ac-285e-4e27-a3c0-795bfd908f42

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
theorem _root_.solution : zv ∈ V w e zv sv := Set.mem_union_right _ (Set.mem_insert _ _)
end Formalism.GM.FockB
