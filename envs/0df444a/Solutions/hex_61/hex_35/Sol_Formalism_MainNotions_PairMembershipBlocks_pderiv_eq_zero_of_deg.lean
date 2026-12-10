-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.pderiv_eq_zero_of_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:27.409273+00:00
-- url     : https://prove2.me/submissions/f2b38fc6-2057-47f9-9a5b-be373f19a555

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_4d.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValuationGeOfLeAddOne
import Theorems.hex_ff.hex_65.Thm_Formalism_MainNotions_PairMembershipBlocks_pderiv_mono_zero
import Theorems.hex_d0.hex_fb.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_mem_Pol__f0c258606e91

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {d : ι → ℕ} (x0 : ι) (a : Fin n) (h0 : d x0 = 0)
    {H : MvPolynomial (ι × Fin n) R} (hH : H ∈ Pol R n d) : pderiv (x0, a) H = 0 := by
  rw [mem_Pol'] at hH
  rw [H.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  apply pderiv_mono_zero
  have h1 := hH m hm x0
  rw [h0] at h1
  unfold multideg at h1
  exact (Finset.sum_eq_zero_iff.mp h1) a (Finset.mem_univ a)
end Formalism.MainNotions.PairMembershipBlocks
