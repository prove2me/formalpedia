-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Rat.maj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:52:51.246144+00:00
-- url     : https://prove2.me/submissions/c984b5e4-b575-45d8-bce6-d69a8cc197c9

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_Col_GFamS_Rat_toCSDOf
import Theorems.hex_81.hex_38.Thm_Formalism_L2_Col_GFamS_PosH_met
import Theorems.hex_14.hex_42.Thm_Formalism_L2_Col_GFamS_isSesq_ipAt
import Theorems.hex_a4.hex_72.Thm_Formalism_L2_Col_GFamS_gram_ipAt
import Theorems.hex_32.hex_a4.Thm_Formalism_L2_Col_GFamS_Rat_posH
import Theorems.hex_dd.hex_62.Thm_Formalism_L2_Col_GSD_PosH_met
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_Col_GSD_gram_ipAt
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_Col_GSD_isSesq_ipAt
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_sesq_eq_sum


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
variable (F)
variable {F}
variable (F)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace Rat
theorem _root_.solution (R : F.Rat) (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) :
    majAt (F.hB h) (stdFrame (F.hGram h)) v φ ψ = F.ipAt h v φ ψ := by
  rw [sesq_eq_sum (isSesq_maj (F.hB h) (stdFrame (F.hGram h))) (F.hB h) v φ ψ,
    sesq_eq_sum (F.isSesq_ipAt h) (F.hB h) v φ ψ, gramOf_maj,
    F.gram_ipAt h (csd_hasRatBasis _ (R.toCSDOf h F.outSec)) v]
  have := (R.posH h).met v
  unfold metOf at this
  rw [this]
end Rat
end Formalism.L2.Col.GFamS
