-- Prove2me | solution 1 for Formalism.L2.Col.GSD.PosH.sub_numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:14:05.888156+00:00
-- url     : https://prove2.me/submissions/18824a75-3fc4-4282-b04d-7247d0058b4e

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_Col_GSD_PosH_frameOK
import Theorems.hex_12.hex_b3.Thm_Formalism_L2_Col_GSD_PosH_sub_norm
import Theorems.hex_3a.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_emb_numbers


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
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
namespace Formalism.L2.Col.GSD
namespace PosH
theorem _root_.solution {h : S.Ok} (hp : S.PosH h) (L' : Submodule (𝓞 K) S.EqFun) (U : Submodule K S.EqFun)
    (L : Submodule (𝓞 K) U) (hL : L.FG) :
    (S.subH h U L).mu = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).mu ∧
    (S.subH h U L).muMax = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).muMax ∧
    (S.subH h U L).muMin = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).muMin := by
  have h1 := ((emb_numbers K (S.subH h U L) (S.toH h L') U.subtype (hp.frameOK L')
    (Submodule.injective_subtype U) (fun v x => hp.sub_norm U v x)).2 L).2 hL
  exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
end PosH
end Formalism.L2.Col.GSD
