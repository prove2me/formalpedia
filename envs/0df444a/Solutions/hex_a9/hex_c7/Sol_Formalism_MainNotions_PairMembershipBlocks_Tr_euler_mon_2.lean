-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.Tr.euler_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:12:44.404133+00:00
-- url     : https://prove2.me/submissions/48db95f4-1e47-4201-b5b4-fb2eb4f9b1c6

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_39.hex_46.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_X_mul_mon
import Theorems.hex_0d.hex_31.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_succ
import Theorems.hex_cd.hex_16.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_zero
import Theorems.hex_a8.hex_32.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_exists_add_single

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {σ R : Type*} [CommSemiring R]
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (i : σ) (s : σ →₀ ℕ) (q : R) : X i * pderiv i (monomial s q) = monomial s (s i • q) := by
  by_cases h : s i = 0
  · rw [pderiv_mon_zero i s q h, mul_zero, h, zero_smul, map_zero]
  · obtain ⟨s', rfl⟩ := exists_add_single i s h
    rw [pderiv_mon_succ, X_mul_mon, Finsupp.add_apply, Finsupp.single_eq_same]
end Formalism.MainNotions.PairMembershipBlocks.Tr
