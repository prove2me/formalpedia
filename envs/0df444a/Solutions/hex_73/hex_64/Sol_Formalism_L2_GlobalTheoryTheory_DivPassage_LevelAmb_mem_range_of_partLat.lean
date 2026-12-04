-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.mem_range_of_partLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:27:57.061152+00:00
-- url     : https://prove2.me/submissions/e17ff457-c8e4-43aa-9e66-f7cbe81bf3c4

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
theorem _root_.solution {e : Matrix (Fin A.Dg) (Fin A.Dg) K} {y : Fin A.Dg → K} (hy : y ∈ A.partLat e) :
    y ∈ LinearMap.range e.mulVecLin := hy.2
end Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
