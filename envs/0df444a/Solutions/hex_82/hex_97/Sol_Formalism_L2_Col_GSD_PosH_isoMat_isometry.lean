-- Prove2me | solution 1 for Formalism.L2.Col.GSD.PosH.isoMat_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:10.719836+00:00
-- url     : https://prove2.me/submissions/5bb8e0fb-5b1a-4e9d-a728-5c0b743fabb8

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
import Theorems.hex_69.hex_b7.Thm_Formalism_L2_Col_unitary_of_metric_restriction
import Theorems.hex_f5.hex_b0.Thm_Formalism_L2_Col_GSD_subMat_injective
import Theorems.hex_dd.hex_62.Thm_Formalism_L2_Col_GSD_PosH_met
import Theorems.hex_c7.hex_aa.Thm_Formalism_L2_DIV_restrFrameSpec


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
namespace Formalism.L2.Col.GSD
namespace PosH
theorem _root_.solution {h : S.Ok} (hp : S.PosH h) (U : Submodule K S.EqFun) (v : InfinitePlace K) :
    (S.isoMat h U v)ᴴ * S.isoMat h U v = 1 := by
  have hs := Formalism.L2.DIV.restrFrameSpec K _ _ (S.hGram h) hp (S.subMat h U) (S.subMat_injective h U) v
  unfold isoMat
  refine unitary_of_metric_restriction (stdFrame (S.hGram h) v) ((S.subMat h U).map v.embedding) _ hs.1 ?_
  rw [hp.met v]
  exact hs.2.1
end PosH
end Formalism.L2.Col.GSD
