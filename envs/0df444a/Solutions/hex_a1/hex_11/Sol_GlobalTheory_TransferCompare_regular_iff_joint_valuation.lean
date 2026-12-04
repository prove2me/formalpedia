-- Prove2me | solution 1 for GlobalTheory.TransferCompare.regular_iff_joint_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:59.591514+00:00
-- url     : https://prove2.me/submissions/2b37defa-1491-4a20-8b47-5a8d6fcd0177

import Mathlib
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OrderValuation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Theorems.hex_16.hex_b0.Thm_GlobalTheory_TransferCompare_regular_iff_joint
import Theorems.hex_43.hex_3f.Thm_GlobalTheory_TransferCompare_noCommonZero_iff_of_sec
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_ordVal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TransferCompare
open Formalism.L2.Pj NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.PjFree (valSet algCls cusp Unf regular₂ trivSet isVal_valSet DomWt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36 (algVal allVal ordVal Comb LeastLe Transfer TransferAt TransferInt TransferComb TransferLeast
  ordVal_smul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c U}
variable (Xo c)
variable (U)
namespace GlobalTheory.TransferCompare
theorem _root_.solution : regular₂ Xo c U ↔ JointInt Xo c U ∧
    JointComb Xo c U (fun w => GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w) ∧
    JointLeast Xo c U (fun w => GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w) := by
  have e : ∀ {a n m} {w : Fin m → Rul Xo c}, (∀ k, w k ∈ cusp Xo c U a n) →
      (Formalism.L2.PjFree.NoCommonZero Xo c w ↔ GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w) :=
    fun hw => noCommonZero_iff_of_sec fun k => Formalism.L2.PjFree.cusp_le_sec Xo c U _ _ (hw k)
  rw [regular_iff_joint]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact ⟨fun h aL nL aE nE hL hE m w hw hz => h aL nL aE nE hL hE m w hw ((e hw).2 hz),
      fun h aL nL aE nE hL hE m w hw hz => h aL nL aE nE hL hE m w hw ((e hw).1 hz)⟩
  · exact ⟨fun h aL nL hL m w hw hz => h aL nL hL m w hw ((e hw).2 hz),
      fun h aL nL hL m w hw hz => h aL nL hL m w hw ((e hw).1 hz)⟩
end GlobalTheory.TransferCompare
