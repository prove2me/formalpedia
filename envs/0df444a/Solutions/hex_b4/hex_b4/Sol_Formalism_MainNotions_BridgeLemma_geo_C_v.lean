-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_C_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:33.229511+00:00
-- url     : https://prove2.me/submissions/315dced8-fafc-48d6-8f1a-613dbdd31d6c

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_59.hex_78.Thm_Formalism_MainNotions_BridgeLemma_geo_C_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (v : ι → S.V) (h : IsUnit (geoGram v).det) (i l : ι) :
    geoC v i (v l) = if i = l then 1 else 0 := by
  rw [geo_C_apply]
  have h1 : (geoGram v)⁻¹ * geoGram v = 1 := Matrix.nonsing_inv_mul _ h
  have h2 := congrFun (congrFun h1 i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  exact h2
end Formalism.MainNotions.BridgeLemma
