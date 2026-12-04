-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.chainMu_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:43.39128+00:00
-- url     : https://prove2.me/submissions/af178670-ec2c-48ec-bc82-a90fb0f24dee

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_39.hex_a9.Thm_Formalism_MainNotions_G_CmpJ_KLxMu_eq_KL
import Theorems.hex_92.hex_98.Thm_Formalism_MainNotions_G_CmpJ_chainMu_apply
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
theorem _root_.solution (S : CmpUpMu c Tw u μ w h Lv) (j : ℕ) (hj : j < D.R.m) (hK : (Tw.fm u μ).KRat j)
    (x : ((Tw.fm u μ).lat j).V) : (chainMu S).Kz j (S.cmp j x) = S.cmp (j + 1) ((Tw.fm u μ).KL j hK x) := by
  rw [chainMu_apply S j hj, KLxMu_eq_KL j hK]
end Formalism.MainNotions.G.CmpJ
