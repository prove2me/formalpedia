-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.comap_inc_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:44.537932+00:00
-- url     : https://prove2.me/submissions/4df9749f-cbc8-45ef-a752-a5d0c6930b2e

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Theorems.hex_05.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Tw_ret_inc
import Theorems.hex_ed.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Tw_twist_le_comap_ret

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) (W : Ideal (MRing ι)) : (twist p W).comap inc = W := by
  refine le_antisymm (fun f hf => ?_) (fun f hf => ?_)
  · have := twist_le_comap_ret p W hf
    simpa [ret_inc] using this
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
end GlobalTheory.CompanionTheory.Ar.Tw
