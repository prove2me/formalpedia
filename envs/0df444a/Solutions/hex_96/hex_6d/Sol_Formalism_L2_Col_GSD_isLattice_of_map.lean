-- Prove2me | solution 1 for Formalism.L2.Col.GSD.isLattice_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:28.38442+00:00
-- url     : https://prove2.me/submissions/d6a5a4e5-cc12-47f9-b7ae-ad65f3ce64bf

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
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
variable (S)
namespace Formalism.L2.Col.GSD
theorem _root_.solution (h : S.Ok) (L : Submodule (𝓞 K) S.EqFun)
    (hL : Submodule.IsLattice K (L.map ((S.hCoord h).toLinearMap.restrictScalars (𝓞 K)))) :
    Submodule.IsLattice K L := by
  refine ⟨Submodule.fg_of_fg_map_injective ((S.hCoord h).toLinearMap.restrictScalars (𝓞 K)) (S.hCoord h).injective hL.fg, ?_⟩
  have h1 := hL.span_eq_top
  have h2 : Submodule.span K ((L.map ((S.hCoord h).toLinearMap.restrictScalars (𝓞 K)) :
      Submodule (𝓞 K) (Fin (S.hDim h) → K)) : Set (Fin (S.hDim h) → K)) =
      (Submodule.span K (L : Set S.EqFun)).map (S.hCoord h).toLinearMap := by
    rw [Submodule.map_span]
    rfl
  rw [h2] at h1
  have h3 := congrArg (Submodule.comap (S.hCoord h).toLinearMap) h1
  rwa [Submodule.comap_map_eq_of_injective (S.hCoord h).injective, Submodule.comap_top] at h3
end Formalism.L2.Col.GSD
