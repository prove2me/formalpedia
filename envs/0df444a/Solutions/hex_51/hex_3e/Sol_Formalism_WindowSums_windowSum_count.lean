-- Prove2me | solution 1 for Formalism.WindowSums.windowSum_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:01.498913+00:00
-- url     : https://prove2.me/submissions/020bb5db-d911-4b3f-b87c-38a86b8dfed4

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_fe.hex_8b.Def_Formalism_WindowSums_AnnihilatorPolynomials_WindowSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open Finset
namespace Formalism.WindowSums
theorem _root_.solution (a : ℤ) (L : ℕ) (r : ℤ) (hr : 0 < r) :
    ((((Finset.Ico a (a + L)).filter (fun x => r ∣ x)).card : ℕ) : ℝ) ≤ (L : ℝ) / (r : ℝ) + 1 := by
  have hmaps : ∀ x ∈ (Finset.Ico a (a + L)).filter (fun x => r ∣ x),
      (x - a) / r ∈ Finset.Icc (0 : ℤ) ((L : ℤ) / r) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_Icc]
    exact ⟨Int.ediv_nonneg (by linarith) hr.le, Int.ediv_le_ediv hr (by linarith)⟩
  have hinj : Set.InjOn (fun x => (x - a) / r)
      ((Finset.Ico a (a + L)).filter (fun x => r ∣ x) : Set ℤ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    obtain ⟨k, rfl⟩ := hx.2
    obtain ⟨m, rfl⟩ := hy.2
    simp only at hxy
    rw [show r * k - a = -a + r * k by ring, show r * m - a = -a + r * m by ring,
      Int.add_mul_ediv_left _ _ hr.ne', Int.add_mul_ediv_left _ _ hr.ne'] at hxy
    have : k = m := by linarith
    rw [this]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hq0 : 0 ≤ (L : ℤ) / r := Int.ediv_nonneg (by positivity) hr.le
  rw [Int.card_Icc, sub_zero] at hcard
  have hc : ((((Finset.Ico a (a + L)).filter (fun x => r ∣ x)).card : ℕ) : ℝ) ≤
      (((L : ℤ) / r : ℤ) : ℝ) + 1 := by
    have h1 : ((((Finset.Ico a (a + L)).filter (fun x => r ∣ x)).card : ℕ) : ℤ) ≤ (L : ℤ) / r + 1 := by
      have := Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ (L : ℤ) / r + 1)
      omega
    exact_mod_cast h1
  have hdiv : (((L : ℤ) / r : ℤ) : ℝ) ≤ (L : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    exact_mod_cast Int.ediv_mul_le (L : ℤ) hr.ne'
  linarith
end Formalism.WindowSums
