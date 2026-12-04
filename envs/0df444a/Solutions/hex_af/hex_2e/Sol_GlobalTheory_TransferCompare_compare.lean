-- Prove2me | solution 1 for GlobalTheory.TransferCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:17:12.052934+00:00
-- url     : https://prove2.me/submissions/3f0fb431-a052-469a-867c-acc5995e0454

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
import Theorems.hex_24.hex_13.Thm_GlobalTheory_TransferCompare_trivSet_eq
import Theorems.hex_b2.hex_3e.Thm_GlobalTheory_TransferCompare_regular_of_transfer
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_TransferCompare_regular_of_transferAt
import Theorems.hex_73.hex_80.Thm_GlobalTheory_TransferCompare_evalWD_framed
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_TransferCompare_frBC_framed
import Theorems.hex_43.hex_3f.Thm_GlobalTheory_TransferCompare_noCommonZero_iff_of_sec
import Theorems.hex_01.hex_59.Thm_GlobalTheory_TransferCompare_forall_domWt
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_TransferCompare_regular_iff_joint_valuation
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
theorem _root_.solution :
    Formalism.L2.PjFree.trivialClassCondition Xo c = GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.trivialClassCondition Xo c ∧ trivSet Xo c = ordVal Xo c ∧
    (∀ P : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Prop, (∀ w : DomWt E, P w.1.1 w.1.2) ↔ ∀ a n, Dom a n → P a n) ∧
    (∀ (a : (E →+* ℂ) × ℕ → ℕ) (n m : ℕ) (w : Fin m → Rul Xo c), (∀ k, w k ∈ sec Xo c a n) →
      (Formalism.L2.PjFree.NoCommonZero Xo c w ↔ GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w)) ∧
    (regular₂ Xo c U ↔ JointInt Xo c U ∧ JointComb Xo c U (fun w => GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w) ∧
      JointLeast Xo c U (fun w => GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w)) ∧
    (Transfer Xo c U → regular₂ Xo c U) ∧ (TransferAt Xo c U → regular₂ Xo c U) :=
  ⟨rfl, trivSet_eq Xo c, forall_domWt, fun _ _ _ _ hw => noCommonZero_iff_of_sec hw, regular_iff_joint_valuation Xo c U,
    regular_of_transfer (evalWD_framed Xo c) (frBC_framed Xo c),
    regular_of_transferAt (evalWD_framed Xo c) (frBC_framed Xo c)⟩
end GlobalTheory.TransferCompare
