-- Prove2me | solution 1 for GlobalTheory.Fc.Row.of_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:54.685554+00:00
-- url     : https://prove2.me/submissions/36d919f9-7ba0-429d-8360-db7dd3fe507b

import Mathlib
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ColumnCompatibleSelection
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_Fc_Row_of_tied
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.EX GlobalTheory.EX.OB
open GlobalTheory GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Q Q' : V4.Slot} {Lk : LkT Bundle}
namespace GlobalTheory.Fc
namespace Row
theorem _root_.solution {Lk' : LkT Ind.Part} (hQ : ∀ K X f T c, Q K X f T c → Q' K X f T c)
    (hL : EvP fun _ K => ∀ β : BPt K, β.Is Q → ∀ (c : ℝ) (b : Bundle β.D β.O c), Lk K β c b → ∃ t : b.Comparison₂, Lk' K β c (b.part t))
    {H : ∀ 𝒜 : FamClass, RawSel Ind.Part 𝒜 → Prop} (h : Row Q' Lk' H) :
    Row Q Lk fun 𝒜 σ => ∃ τ : TieSel σ, H 𝒜 (partSel σ τ) :=
  Row.of_tied (Lk' := fun K β c b => Lk' K β c (TiedBundle.part _ _ c b)) hQ hL
    (H := fun 𝒜 σ => H 𝒜 (RawSel.map TiedBundle.part σ))
    (Row.map (Bd := TiedBundle) TiedBundle.part (fun _ _ _ _ _ t => t) (fun _ _ _ _ _ t => t) h)
end Row
end GlobalTheory.Fc
