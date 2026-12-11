-- Prove2me | solution 1 for GlobalTheory.AtG.RX.rowPin_of_rx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T05:00:47.280686+00:00
-- url     : https://prove2.me/submissions/aac6b009-af55-4167-9e75-dc74dee313fc

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowFormsMatchPeriodMapOfFurtherProperties
import Theorems.hex_25.hex_9a.Thm_GlobalTheory_AtG_RX_lat_of_rx
import Theorems.hex_4c.hex_37.Thm_GlobalTheory_AtG_RX_rowPin_core
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat GlobalTheory.Mem.Df GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped Matrix
open GlobalTheory GlobalTheory.AtG GlobalTheory.AtG.RX
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
  {p0 : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0}
namespace GlobalTheory.AtG.RX
theorem _root_.solution : ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl)
    (p0 : BaseLevelRowSide (w.D Z)) (t : RowsT K w Z Wt p0), RX K B f T w Z Wt p0 t → ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a := by
  intro K B f T w Z Wt p0 t x a u
  obtain ⟨hg, hl⟩ := lat_of_rx (t := t) x a
  by_cases ha : a = (w.D Z).what₂.mu0
  · subst ha
    exact ⟨Z.W.eMt0 u, fun _ => HEq.rfl, fun hn => absurd rfl hn,
      rowPin_core w.I w.ok w.l t.hX Z x.e u _ (Z.W.eMt0 u) (x.eMt0 u) hg hl⟩
  · exact ⟨Z.W.eMtTw u a, fun hn => absurd hn ha, fun _ => rfl,
      rowPin_core w.I w.ok w.l t.hX Z x.e u a (Z.W.eMtTw u a) (x.eMtTw u a) hg hl⟩
end GlobalTheory.AtG.RX
