-- Prove2me | solution 1 for GlobalTheory.TransferCompare.regular_of_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:17:40.95081+00:00
-- url     : https://prove2.me/submissions/409f5d8e-2b26-42f2-8c04-0c498fcc35f4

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
import Theorems.hex_79.hex_88.Thm_GlobalTheory_TransferCompare_noCommonZero_of_closed
import Theorems.hex_16.hex_b0.Thm_GlobalTheory_TransferCompare_regular_iff_joint
import Theorems.hex_87.hex_92.Thm_GlobalTheory_TransferCompare_exists_place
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
namespace GlobalTheory.TransferCompare
theorem _root_.solution
    (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z)) (hB : GlobalTheory.Reg.FrBC Xo c)
    (h : Transfer Xo c U) : regular₂ Xo c U := by
  obtain ⟨la₀⟩ := exists_place (c := c)
  refine (regular_iff_joint Xo c U).2 ⟨fun a n hd F hF h0 => ?_, fun aL nL aE nE hL hE m w hw hz η hη ν c' hc h0 => ?_,
    fun aL nL hL m w hw hz ν h0 la => ?_⟩
  · exact ⟨fun la => (h.1 la a n hd F hF (h0 la)).1, (h.1 la₀ a n hd F hF (h0 la₀)).2⟩
  · have hz' := noCommonZero_of_closed hW hB (fun k => (Formalism.L2.PjFree.cusp_le_sec Xo c U _ _ (hw k)).1) hz
    exact ⟨fun la => (h.2.1 la aL nL aE nE hL hE m w hw hz' η hη _ c' hc (h0 la)).1,
      (h.2.1 la₀ aL nL aE nE hL hE m w hw hz' η hη _ c' hc (h0 la₀)).2⟩
  · have hz' := noCommonZero_of_closed hW hB (fun k => (Formalism.L2.PjFree.cusp_le_sec Xo c U _ _ (hw k)).1) hz
    exact (h.2.2 la aL nL hL m w hw hz' _ (h0 la)).1
end GlobalTheory.TransferCompare
