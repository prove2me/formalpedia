-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.hasUniv_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:50.205745+00:00
-- url     : https://prove2.me/submissions/e0b43cb1-c380-4340-b742-e389cda3407a

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
namespace UpperTheory.V.Af.CuspFin
theorem _root_.solution (n : ℕ) : HasUniv PEmpty n := by
  refine ⟨ℂ, inferInstance, inferInstance, fun v => v.elim, ⟨fun v => v.elim, fun v => v.elim⟩, ?_,
    fun A _ _ _ _ => ⟨Algebra.ofId ℂ A, fun v => v.elim⟩, fun z _ => Subalgebra.algebraMap_mem _ z⟩
  exact eq_top_iff.2 fun z _ => Subalgebra.algebraMap_mem _ z
end UpperTheory.V.Af.CuspFin
