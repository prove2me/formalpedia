-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.entN_br
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:42:59.152586+00:00
-- url     : https://prove2.me/submissions/b75e1991-695d-4833-90ca-57625122579a

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_bb.hex_4f.Thm_GlobalTheory_GLm_Cell_entN_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution {a b n : ℕ} (M : Mt g n) {u v : ℕ} (hu : u < b) (hv : v < b) :
    entN (br a b M) u v = entN M (a + u) (a + v) :=
  entN_fun (fun i j => entN M (a + i) (a + j)) hu hv
end GlobalTheory.GLm.Cell
