-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.padic_lattice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:14.666556+00:00
-- url     : https://prove2.me/submissions/6c4fa227-dba9-437c-a232-eda72c214775

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_2e.hex_86.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_exponent_eq_exact_holds
import Theorems.hex_9f.hex_4f.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_lattice_bound
import Theorems.hex_19.hex_e4.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_exponent_bound
import Theorems.hex_b9.hex_51.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_finite_over_padic_holds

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
theorem _root_.solution : TheoremAPadic := by
  intro l _ O _ _ _ _ _ hinj ι _ r n hn ν hν G _ Γ K ρK
  obtain ⟨hloc, hchar, hlO⟩ := finite_over_padic_holds l O hinj
  have hl : l.Prime := Fact.out
  exact ⟨fun i => exponent_eq_exact_holds O l hl hlO (r i) (n i) (hn i) (ν i),
    (real_lattice_bound O l hl hlO ι r n hn ν hν G Γ K ρK).1,
    fun hAZ => (real_exponent_bound hAZ O l hl hlO ι r n hn ν hν G Γ K ρK).1⟩
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
