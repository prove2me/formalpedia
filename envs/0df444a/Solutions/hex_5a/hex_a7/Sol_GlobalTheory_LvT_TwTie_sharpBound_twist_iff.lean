-- Prove2me | solution 1 for GlobalTheory.LvT.TwTie.sharpBound_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:12:03.126182+00:00
-- url     : https://prove2.me/submissions/2c7418ba-311c-436b-a9c4-3197635ea0f4

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_19.hex_a3.Thm_GlobalTheory_LvT_SharedBy_ET_eq
import Theorems.hex_d6.hex_02.Thm_GlobalTheory_LvT_SharedBy_Nlam_iff
import Theorems.hex_27.hex_f5.Thm_GlobalTheory_LvT_OverT_tw
import Theorems.hex_8b.hex_13.Thm_GlobalTheory_LvT_TwTie_ET_eq
import Theorems.hex_5a.hex_c0.Thm_GlobalTheory_LvT_TwTie_Nlam_iff
import Theorems.hex_6e.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_ET_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}
namespace GlobalTheory.LvT
namespace TwTie
theorem _root_.solution {Tw : TwForms D} {μ : D.what₂.Tup} (h : TwTie Tw u μ) (hU : UComm (own D u)) :
    Conclusion5Sharp (tw Tw u μ) ↔ TupleChainSharpColumnValuation Tw u μ := by
  refine forall_congr' fun w => ?_
  rw [OverT_tw]
  refine forall_congr' fun hw => forall_congr' fun c => forall_congr' fun n => forall_congr' fun _ => ?_
  rw [h.ET_eq hw]
  refine forall_congr' fun _ => ?_
  constructor
  · intro H x hx
    obtain ⟨y, hy, e⟩ := H (Tw.e0 u μ x) ((h.Nlam_iff hU hw x).mpr hx)
    exact ⟨y, hy, by rw [← Tw.embed_mul_block_embedding]; exact e⟩
  · intro H x' hx
    obtain ⟨x, rfl⟩ := (Tw.e0 u μ).surjective x'
    obtain ⟨y, hy, e⟩ := H x ((h.Nlam_iff hU hw x).mp hx)
    rw [← Tw.embed_mul_block_embedding] at e
    exact ⟨y, hy, e⟩
end TwTie
end GlobalTheory.LvT
