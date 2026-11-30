-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.frame_invariance_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:36:57.504833+00:00
-- url     : https://prove2.me/submissions/bb404de6-6241-4d9a-a83c-d623b7ef7f3f

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Theorems.hex_94.hex_67.Thm_Formalism_RepresentationBoundsCohomology_N2_superadditivity_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatFrameInv := by
  unfold StatFrameInv
  intro ℓ _ E _ I Cf Cf' h0 h0' hCf hconv r
  have hsup : StatASuper := superadditivity_holds
  unfold StatASuper at hsup
  have hL : ∀ k : ℕ, ((ℓ : E) ^ k) ∈ I := fun k => pow_mem (natCast_mem I ℓ) k
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [h0', mul_one]
      exact hL _
    · have hs := hconv r hr
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
        Finset.sum_range_succ', h0, one_mul, Nat.sub_zero] at hs
      have hCr : Cf' r = -∑ k ∈ Finset.range r, Cf (k + 1) * Cf' (r - (k + 1)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hs
      rw [hCr, mul_neg, Finset.mul_sum]
      apply neg_mem
      apply sum_mem
      intro k hk
      rw [Finset.mem_range] at hk
      have hle : aH ℓ (k + 1) + aH ℓ (r - (k + 1)) ≤ aH ℓ r := by
        have h7 := hsup ℓ (k + 1) (r - (k + 1))
        rwa [Nat.add_sub_cancel' (by omega)] at h7
      have hcomm : Commute ((ℓ : E) ^ aH ℓ (r - (k + 1))) (Cf (k + 1)) :=
        (Nat.cast_commute ℓ (Cf (k + 1))).pow_left _
      have heq : (ℓ : E) ^ aH ℓ r * (Cf (k + 1) * Cf' (r - (k + 1))) =
          (ℓ : E) ^ (aH ℓ r - (aH ℓ (k + 1) + aH ℓ (r - (k + 1)))) *
            ((ℓ : E) ^ aH ℓ (k + 1) * Cf (k + 1)) *
            ((ℓ : E) ^ aH ℓ (r - (k + 1)) * Cf' (r - (k + 1))) := by
        conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, pow_add]
        simp only [mul_assoc]
        rw [← mul_assoc ((ℓ : E) ^ aH ℓ (r - (k + 1))) (Cf (k + 1)), hcomm.eq, mul_assoc]
      rw [heq]
      exact mul_mem (mul_mem (hL _) (hCf _)) (ih _ (by omega))
end Formalism.RepresentationBoundsCohomology.N2
