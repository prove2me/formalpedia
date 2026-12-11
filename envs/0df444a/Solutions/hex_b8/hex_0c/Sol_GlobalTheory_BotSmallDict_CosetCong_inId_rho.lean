-- Prove2me | solution 1 for GlobalTheory.BotSmallDict.CosetCong.inId_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:10.988275+00:00
-- url     : https://prove2.me/submissions/b9651b7c-52e5-4943-9f8c-8bbbd0ae8df7

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_0e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumInfPartIntegralOneSubMem
import Definitions.hex_dd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetIffMaximalLevelCongruentConjIdeal
import Theorems.hex_64.hex_0c.Thm_GlobalTheory_BotSmallDict_CosetCong_rho_int
import Theorems.hex_58.hex_65.Thm_GlobalTheory_BotSmallDict_CosetCong_rho_bij
import Theorems.hex_80.hex_e2.Thm_GlobalTheory_BotSmallDict_CosetCong_rho_inc
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_BotSmallDict_CosetCong_mem_map_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_58.hex_e0.Thm_Formalism_FourierDecayAlt_P_Qx8_rho_int
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.BotSmallDict GlobalTheory.BotSmallDict.CosetCong
open GlobalTheory.BotClassDict GlobalTheory.BotFormula
variable {D : D7}
namespace GlobalTheory.BotSmallDict.CosetCong
theorem _root_.solution (I : Ideal (𝓞 D.host.E)) (y : Formalism.MainNotions.StandardLatticesGL3.AE D) :
    GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.InId I (rho D y) ↔ y ∈ hatId D I :=
  mem_map_iff (rho D) rho_bij (OhE D) (Formalism.L2.Herm.intAf D.host.F D.host.E) rho_int (fun b : 𝓞 D.host.E => inc D (b : D.host.E))
    (Formalism.L2.DIV.oToS D.host.F D.host.E) rho_inc I y
end GlobalTheory.BotSmallDict.CosetCong
