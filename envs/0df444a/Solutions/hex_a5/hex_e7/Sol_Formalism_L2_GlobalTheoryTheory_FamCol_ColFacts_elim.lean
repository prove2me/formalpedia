-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamCol.ColFacts.elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:15.640857+00:00
-- url     : https://prove2.me/submissions/1e2ee8ac-cc7f-442f-996b-4e8b06e7e08e

import Definitions.hex_62.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_FamCol
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {I : Type} {m : ℕ}
  (C : ColIface K I) {P : PlDat K I} (R : RowArg C.toColObj)
namespace Formalism.L2.GlobalTheoryTheory.FamCol
namespace ColFacts
theorem _root_.solution {C : ColObj K I} (h : ColFacts C) {p : ColObj K I → Prop}
    (hp : ∀ J : ColIface K I, p J.toColObj) : p C := by
  obtain ⟨J, rfl⟩ := h
  exact hp J
end ColFacts
end Formalism.L2.GlobalTheoryTheory.FamCol
