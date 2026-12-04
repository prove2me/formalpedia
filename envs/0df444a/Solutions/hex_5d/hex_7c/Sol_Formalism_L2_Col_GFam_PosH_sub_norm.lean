-- Prove2me | solution 1 for Formalism.L2.Col.GFam.PosH.sub_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:01:52.031036+00:00
-- url     : https://prove2.me/submissions/65077a31-ad8c-465c-a63a-c4cbe15c0b5a

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_a9.hex_b3.Thm_Formalism_L2_Col_GFam_PosH_sub_maj
import Theorems.hex_64.hex_97.Thm_Formalism_L2_Col_GSD_PosH_sub_maj
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt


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
namespace Formalism.L2.Col.GFam
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) (U : Submodule K F.Forms) (v : InfinitePlace K) (x : U) :
    normAt (F.subB h U) (restrFrame (F.subMat h U) (F.hGram h)) v x =
      normAt (F.hB h) (stdFrame (F.hGram h)) v (x : F.Forms) := by
  rw [normAt_eq_sqrt, normAt_eq_sqrt, hp.sub_maj]
end PosH
end Formalism.L2.Col.GFam
