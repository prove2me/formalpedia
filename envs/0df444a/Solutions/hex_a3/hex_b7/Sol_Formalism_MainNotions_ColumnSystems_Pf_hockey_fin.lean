-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.hockey_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:02:10.762222+00:00
-- url     : https://prove2.me/submissions/1537a9e9-375f-4fdf-b0ef-44171bf39549

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_32.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_hockey

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (r B : ℕ) (hr : 1 ≤ r) :
    ∑ᶠ jp : ℕ, (if jp ≤ B then (sdXi r (B - jp) : ℚ) else 0) = (sd r B : ℚ) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have key : ∑ jp ∈ Finset.range (B + 1), Nat.choose (B - jp + r') r' = Nat.choose (B + r' + 1) (r' + 1) := by
    rw [← hockey r' B, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    omega
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (B + 1)) ?_]
  · unfold sd sdXi
    rw [show B + (r' + 1) = B + r' + 1 by omega, ← key, Nat.cast_sum]
    refine Finset.sum_congr rfl fun jp hjp => ?_
    rw [Finset.mem_range] at hjp
    rw [if_pos (by omega), show B - jp + (r' + 1) - 1 = B - jp + r' by omega, show r' + 1 - 1 = r' by omega]
  · intro jp hjp
    rw [Function.mem_support] at hjp
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hjp (if_neg (by omega))
end Formalism.MainNotions.ColumnSystems.Pf
