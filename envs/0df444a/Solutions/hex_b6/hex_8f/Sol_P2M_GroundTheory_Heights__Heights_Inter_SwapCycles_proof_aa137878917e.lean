-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCycles_proof_aa137878917e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:46.90837+00:00
-- url     : https://prove2.me/submissions/57bb95f5-e097-45f8-9fbe-e3296b1586f3

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_80.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_not_mem_of_mem_divSupp_cec28e66e1a5
import Theorems.hex_50.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_divSupp_of_ne_zero_0327083d8eb6
import Theorems.hex_b5.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_apply_eq_fd07f7c3f991
import Theorems.hex_f7.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
import Theorems.hex_63.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_divCycle_eq_zero_of_lt_two_494966552092

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open SwapCyclesAlt
namespace GroundTheory.Heights₂.Heights.Inter
namespace SwapCycles
theorem _root_.solution (hlen2 : LocalLengthMultiplicativity.{0}) : SwapCycles.Statement := by
  intro K _ ι _ P d a a' s s' hP ha ha' hs hs' hnc
  obtain ⟨-, ⟨hPp, hPmh, -⟩, -, hPdim⟩ := hP
  haveI := hPp
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hz : ∀ (b b' : MRing ι) (c c' : K → ℕ), IsMultiHomog b c → IsMultiHomog b' c' → b ∉ P →
        (∀ W ∈ divSupp P b, b' ∉ W) → ((divCycle P b).sum fun W m => m • divCycle W b') = 0 := by
      intro b b' c c' hb hb' hbP hno
      refine Finset.sum_eq_zero fun W hW => ?_
      have hWd := mem_divSupp_of_ne_zero (Finsupp.mem_support_iff.mp hW)
      dsimp only
      rw [divCycle_eq_zero_of_lt_two hPmh hPdim hd hb hb' hbP hWd (hno W hWd), smul_zero]
    rw [hz s s' a a' ha ha' hs (fun W hW => not_mem_of_mem_divSupp hs' hnc hW),
      hz s' s a' a ha' ha hs' (fun W hW => not_mem_of_mem_divSupp hs (fun W h h' => hnc W h' h) hW)]
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    have hPd : ringKrullDim (MRing ι ⧸ P) = ((m + Fintype.card K + 2 : ℕ) : WithBot ℕ∞) := by
      rw [hPdim, show m + 2 + Fintype.card K = m + Fintype.card K + 2 by omega]
    ext U
    rw [sum_apply_eq, sum_apply_eq]
    exact coeff_eq hlen2 hPd hs hs' hnc
end SwapCycles
end GroundTheory.Heights₂.Heights.Inter
