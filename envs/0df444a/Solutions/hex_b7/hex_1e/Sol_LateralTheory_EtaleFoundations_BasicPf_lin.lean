-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.BasicPf.lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:33.641133+00:00
-- url     : https://prove2.me/submissions/3c93622f-bf90-498e-8099-1f379e848343

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_d0.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainEvaluationPrecompSpaceMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.BasicPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.BasicPf
theorem _root_.solution : EtaleSimplicialCochainEvaluationAdditive := by
  intro R _ E I n α β p s h U x
  exact ⟨map_add (evH p s h U x) α β, map_sub (evH p s h U x) α β, map_zero (evH p s h U x),
    fun c => map_zsmul (evH p s h U x) c α⟩
end LateralTheory.EtaleFoundations.BasicPf
