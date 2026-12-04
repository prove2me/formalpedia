-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.general_linear_lattice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:03.752454+00:00
-- url     : https://prove2.me/submissions/7f7f9d4d-0627-46b4-be87-f32480c37598

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_9f.hex_4f.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_lattice_bound
import Theorems.hex_19.hex_e4.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_exponent_bound
import Theorems.hex_f4.hex_06.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_delta_stable_holds
import Theorems.hex_3b.hex_37.Thm_Formalism_RankGapBounds_FormsTensorLocalization_forms_in_equivalence_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : TheoremAGL := by
  intro O _ _ _ _ l hl hlO ι _ r n hn ν hν G _ Γ K φ
  have hU := (delta_stable_holds O ι r n hn ν).2 G K φ
  exact ⟨⟨hU, forms_in_equivalence_holds G Γ K O _ (levelRep O r n ν K φ) (Delta O r n hn ν) hU⟩,
    (real_lattice_bound O l hl hlO ι r n hn ν hν G Γ K _).1,
    fun hA => (real_exponent_bound hA O l hl hlO ι r n hn ν hν G Γ K _).1⟩
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
