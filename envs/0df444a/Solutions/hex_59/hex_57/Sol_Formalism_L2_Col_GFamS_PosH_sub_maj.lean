-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.PosH.sub_maj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:47.064013+00:00
-- url     : https://prove2.me/submissions/8a8c79b2-0bb3-4814-89f9-284e71c19186

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_55.hex_a4.Thm_Formalism_L2_Col_GFamS_subB_equivFun
import Theorems.hex_5e.hex_65.Thm_Formalism_L2_Col_GFamS_subMat_injective
import Theorems.hex_c5.hex_9c.Thm_Formalism_L2_Col_GFam_subB_equivFun
import Theorems.hex_89.hex_53.Thm_Formalism_L2_Col_GFam_subMat_injective
import Theorems.hex_60.hex_99.Thm_Formalism_L2_Col_GSD_subB_equivFun
import Theorems.hex_f5.hex_b0.Thm_Formalism_L2_Col_GSD_subMat_injective
import Theorems.hex_20.hex_c0.Thm_Formalism_L2_Col_thl_majAt_coord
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
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) (U : Submodule K F.Forms) (v : InfinitePlace K) (x y : U) :
    majAt (F.subB h U) (restrFrame (F.subMat h U) (F.hGram h)) v x y =
      majAt (F.hB h) (stdFrame (F.hGram h)) v (x : F.Forms) (y : F.Forms) := by
  rw [thl_majAt_coord (F.subB h U), thl_majAt_coord (F.hB h),
    (restrFrameSpec K _ _ (F.hGram h) hp (F.subMat h U) (F.subMat_injective h U) v).2.2,
    subB_equivFun, subB_equivFun, hB_equivFun, hB_equivFun]
end PosH
end Formalism.L2.Col.GFamS
