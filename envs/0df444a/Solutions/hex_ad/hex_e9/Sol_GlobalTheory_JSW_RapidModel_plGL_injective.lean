-- Prove2me | solution 1 for GlobalTheory.JSW.RapidModel.plGL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:18.09156+00:00
-- url     : https://prove2.me/submissions/75f17b92-fb09-495e-910a-c3ee5878056b

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Theorems.hex_19.hex_41.Thm_GlobalTheory_JSW_map_plGL
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.RapidModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.RapidModel
theorem _root_.solution (w : InfinitePlace E) : Function.Injective (plGL (a := a) w) := fun g h e => by
  have h1 := map_plGL w g w
  rw [e, map_plGL, if_pos rfl, if_pos rfl] at h1
  exact h1.symm
end GlobalTheory.JSW.RapidModel
