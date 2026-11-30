-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.incl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:08.338005+00:00
-- url     : https://prove2.me/submissions/579345b5-c6b7-4140-b368-f38b282eb383

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_98.hex_66.Thm_GlobalTheory_LatticeIndex_incl_apply
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.LatticeIndex
theorem _root_.solution : Function.Injective (incl E n) := by
  intro u v huv
  funext i
  have := congrFun huv i
  rw [incl_apply, incl_apply] at this
  exact FaithfulSMul.algebraMap_injective (𝓞 E) E this
end GlobalTheory.LatticeIndex
