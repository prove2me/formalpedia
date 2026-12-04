-- Prove2me | solution 1 for Formalism.L2.Col.GFam.PosH.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:54:38.16817+00:00
-- url     : https://prove2.me/submissions/11ef4c68-9a48-482f-ad56-73317a9f5183

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_1a.hex_69.Thm_Formalism_L2_Col_GFam_PosH_frameOK
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_Col_GSD_PosH_frameOK
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
variable {F}
variable (F)
variable {F}
namespace Formalism.L2.Col.GFam
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) {L : Submodule (𝓞 K) F.Forms} (hL : Submodule.IsLattice K L) :
    (F.toH h L).Good := ⟨hp.frameOK L, hL.fg, hL.span_eq_top⟩
end PosH
end Formalism.L2.Col.GFam
