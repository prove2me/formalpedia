-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.valScalar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:11:44.936697+00:00
-- url     : https://prove2.me/submissions/a1528a3d-4533-4c51-bf95-55a1c159e27b

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_51.hex_bd.Thm_Formalism_MainNotions_G_CmpJ_valScalar_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hinj : Function.Injective (algebraMap (D.gat u w h).O (D.gat u w h).Kf)) : ValScalar c u w h := by
  intro a s ϖ ha hϖ ho
  obtain ⟨o, ho⟩ := ho
  exact valScalar_gen hinj (c.embW u w h) (D.what₂.places.val w) (c.embW_int u w h) (D.what₂.places.resChar w)
    (D.what₂.places.ramIdx w) (D.what₂.places.ramIdx_pos w) (D.what₂.places.val_resChar w) a _ (D.val_eq w a ha) s ϖ hϖ o ho
end Formalism.MainNotions.G.CmpJ
