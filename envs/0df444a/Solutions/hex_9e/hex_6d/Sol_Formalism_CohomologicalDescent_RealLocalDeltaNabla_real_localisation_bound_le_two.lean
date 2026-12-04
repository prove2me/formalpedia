-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.real_localisation_bound_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:34.551014+00:00
-- url     : https://prove2.me/submissions/b87ca3c5-f42c-4870-acb0-921a8547ac95

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_28.hex_7d.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_localised_forms
import Theorems.hex_eb.hex_f5.Thm_Formalism_CohomologicalDescent_LA_lattice_z_rank_le_two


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
theorem _root_.solution : TheoremARealLocLe2 := by
  intro O _ _ _ _ l hl hlO ι _ r n hn ν hr hν G _ Γ K ρK T _ _ _ _ S
  have he := fun i =>
    Formalism.CohomologicalDescent.LA.lattice_z_rank_le_two (r i) (n i) (hn i) (hr i) (ν i) (hν i) l hl
  have h := pow_sum_smul_mem_localised_forms O l hl hlO ι r n hn ν _ he G Γ K ρK T S
  unfold eSum
  exact h
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
