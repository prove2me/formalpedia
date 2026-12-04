-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.real_lattice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:16:35.9151+00:00
-- url     : https://prove2.me/submissions/c0dee7a3-f165-4e6d-96ad-702dde5e15cc

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_7d.hex_74.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_latIncl_iff_int_incl
import Theorems.hex_d0.hex_7d.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_least_exponent_over_ring
import Theorems.hex_34.hex_30.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_forms_and_min_le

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
theorem _root_.solution : TheoremAReal := by
  intro O _ _ _ _ l hl hlO ι _ r n hn ν hν G _ Γ K ρK
  have he : ∀ i, InclZ (r i) (n i) (hn i) (ν i) l (exZ (r i) (n i) (hn i) (ν i) l) := fun i =>
    (latIncl_iff_int_incl O l hl hlO (r i) (n i) (hn i) (ν i) _).1
      ((least_exponent_over_ring O l hl hlO (r i) (n i) (hn i) (ν i) (hν i) _).2 le_rfl)
  have h := pow_sum_smul_mem_forms_and_min_le O l hl hlO ι r n hn ν (fun i => exZ (r i) (n i) (hn i) (ν i) l) he G Γ K ρK
  unfold exSum
  exact h
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
