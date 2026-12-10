-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.offT_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:50.771095+00:00
-- url     : https://prove2.me/submissions/2c58260e-3e3b-4f52-8b79-91371595af50

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {ι : Type*} {n : ℕ} (T : Set ι)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (m : ι × Fin n →₀ ℕ) (h : ∀ i, i ∉ T → multideg m i = 0) : offT T m = 0 := by
  ext v
  rw [offT, Finsupp.filter_apply]
  by_cases hv : v.1 ∉ T
  · rw [if_pos hv]
    have h1 := h v.1 hv
    unfold multideg at h1
    have h2 : m (v.1, v.2) ≤ ∑ c : Fin n, m (v.1, c) :=
      Finset.single_le_sum (f := fun c : Fin n => m (v.1, c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)
    rw [h1] at h2
    exact Nat.le_zero.1 h2
  · rw [if_neg hv]
    rfl
end Formalism.MainNotions.Proposition5Numerics
