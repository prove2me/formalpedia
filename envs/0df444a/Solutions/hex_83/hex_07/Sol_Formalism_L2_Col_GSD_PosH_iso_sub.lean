-- Prove2me | solution 1 for Formalism.L2.Col.GSD.PosH.iso_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:54.807015+00:00
-- url     : https://prove2.me/submissions/21a202c0-dfbb-45d6-a976-97589493804d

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
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_44.hex_d0.Thm_P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db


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
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
variable (S)
variable {S}
namespace Formalism.L2.Col.GSD
namespace PosH
theorem _root_.solution {h : S.Ok} (hp : S.PosH h) (L : Submodule (𝓞 K) S.EqFun) (U : Submodule K S.EqFun) :
    ∃ I : Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (S.subH h U (L.comap (U.subtype.restrictScalars (𝓞 K)))) (sub (S.toH h L) U),
      ∀ x : U, (I.e x : U) = x := by
  obtain ⟨I, hI⟩ := embIso' (S.subH h U (L.comap (U.subtype.restrictScalars (𝓞 K)))) (S.toH h L) U.subtype U
    (hp.frameOK L) (Submodule.injective_subtype U) (Submodule.range_subtype U) (fun v x => hp.sub_norm U v x) rfl
  exact ⟨I, fun x => Subtype.ext (hI x)⟩
end PosH
end Formalism.L2.Col.GSD
