-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.size_bound_first_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:46:13.11811+00:00
-- url     : https://prove2.me/submissions/7a5f4c40-b256-4ad1-8e28-3de498130fd5

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_af.hex_84.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_sum
import Theorems.hex_7a.hex_2b.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_val_factorial_le_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Finset
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatSizeA := by
  intro ℓ _ hℓ M h H jumps hMH hj
  have hp : ℓ.Prime := Fact.out
  have h3 : 3 ≤ ℓ := by
    have := hp.two_le
    omega
  have h3r : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  set t : ℝ := (ℓ : ℝ) - 1 with ht
  have ht2 : (2 : ℝ) ≤ t := by rw [ht]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hMHr : (M : ℝ) + (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hMH
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.logb ℓ ((H : ℝ) + 1) :=
    Real.logb_nonneg (by linarith) (by linarith)

  have hW0 : 0 ≤ (H : ℝ) * ℓ / t ^ 2 + 3 + Real.logb ℓ ((H : ℝ) + 1) := by positivity
  have hW : (eWA ℓ H : ℝ) ≤ (H : ℝ) * ℓ / t ^ 2 + 3 + Real.logb ℓ ((H : ℝ) + 1) :=
    Nat.floor_le hW0
  have hW2 : (H : ℝ) * ℓ / t ^ 2 ≤ 3 / 2 * ((H : ℝ) / t) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 3 / 2 * ((H : ℝ) / t) * t ^ 2 = 3 / 2 * (H : ℝ) * t := by
      field_simp
    rw [e]
    have : (ℓ : ℝ) = t + 1 := by rw [ht]; ring
    rw [this]
    nlinarith

  have hv := Size.JSet_sum ℓ M h jumps hj
  have hvr : ((∑ j ∈ JSet jumps M, padicValInt ℓ j : ℕ) : ℝ) ≤
      (padicValNat ℓ M.factorial : ℝ) + (padicValNat ℓ (h + M).factorial : ℝ) := by
    exact_mod_cast hv
  have f2 := Size.val_factorial_le_div ℓ M
  have f3 := Size.val_factorial_le_div ℓ (h + M)
  rw [← ht] at f2 f3
  push_cast at f3

  have ha : (aStar ℓ M : ℝ) ≤ (M : ℝ) / t + 1 := by
    unfold aStar
    push_cast
    have := @Nat.cast_div_le ℝ _ _ _ M (ℓ - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← ht] at this
    linarith
  have f4 := Size.val_factorial_le_div ℓ (aStar ℓ M)
  rw [← ht] at f4
  have f5 : (aStar ℓ M : ℝ) / t ≤ ((M : ℝ) / t + 1) / 2 := by
    have h0 : (0 : ℝ) ≤ (aStar ℓ M : ℝ) := Nat.cast_nonneg _
    calc (aStar ℓ M : ℝ) / t ≤ (aStar ℓ M : ℝ) / 2 :=
          div_le_div_of_nonneg_left h0 (by norm_num) ht2
      _ ≤ ((M : ℝ) / t + 1) / 2 := by linarith
  have d1 : (M : ℝ) / t ≤ (H : ℝ) / t := div_le_div_of_nonneg_right (by linarith) htpos.le
  have d2 : (M : ℝ) / t + ((h : ℝ) + (M : ℝ)) / t ≤ 2 * ((H : ℝ) / t) := by
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) htpos.le
  have e0 : 15 / 2 * (H : ℝ) / t = 15 / 2 * ((H : ℝ) / t) := by ring
  have hHt : 0 ≤ (H : ℝ) / t := by positivity
  unfold eUA
  push_cast at hvr ⊢
  rw [e0]
  linarith
end Formalism.RepresentationBoundsCohomology.N2
