-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.chainMu_chainK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:48:51.387275+00:00
-- url     : https://prove2.me/submissions/42905464-2bc1-45d7-b116-abd7d9004768

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_25.hex_94.Thm_Formalism_MainNotions_G_CmpJ_chainMu_Kz
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_20.hex_9c.Thm_Formalism_L2_G_Cmp_extK_mem_spanK
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u μ w h Lv}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (S : CmpUpMu c Tw u μ w h Lv) (j : ℕ) (hj : j ≤ D.R.m) (F : Lv.Fm 0)
    (hF : F ∈ spanK (S.cmp 0)) : (chainMu S).chainK j F ∈ spanK (S.cmp j) := by
  cases j with
  | zero => exact hF
  | succ j =>
    show (chainMu S).Kz j ((chainMu S).chainK j F) ∈ _
    rw [chainMu_Kz S j (by omega)]
    exact extK_mem_spanK _ _ _ _ _ _
end Formalism.MainNotions.G.CmpJ
