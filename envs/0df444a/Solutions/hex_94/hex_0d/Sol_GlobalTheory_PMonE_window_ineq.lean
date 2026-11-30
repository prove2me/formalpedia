-- Prove2me | solution 1 for GlobalTheory.PMonE.window_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T19:33:57.023974+00:00
-- url     : https://prove2.me/submissions/e0723240-b307-4bdd-b644-8403220e4dec

import Mathlib
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WindowAdditive
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_PMonE_window_additive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PMonE
namespace GlobalTheory.PMonE
theorem _root_.solution : ∀ (p h : ℕ), 1 < p → 0 < h → ∀ a ρ : ℤ → ℝ, (∀ J, 0 < a J) → (∀ J, 0 < ρ J) → Antitone a → a 0 < p * a ((h : ℤ) - 1) → (∀ J, a (J + h) = a J / p) → (∀ J, ρ (J + h) = ρ J ^ ((p : ℝ) ^ h)⁻¹) → (∀ J, a (J + 1) * ρ (J + 1) ^ ((p : ℝ) ^ J) = a J * ρ J ^ ((p : ℝ) ^ J)) → ∀ r : ℕ, r < h → ∀ J : ℤ, a J * ρ J ^ ((p : ℝ) ^ r) ≤ a r * ρ r ^ ((p : ℝ) ^ r) ∧ (J < 0 → a J * ρ J ^ ((p : ℝ) ^ r) < a r * ρ r ^ ((p : ℝ) ^ r)) ∧ (J ≤ -(h : ℤ) → a J * ρ J ^ ((p : ℝ) ^ r) ≤ a r * ρ r ^ ((p : ℝ) ^ r) / p) ∧ (3 * (h : ℤ) ≤ J → a J * ρ J ^ ((p : ℝ) ^ r) ≤ a r * ρ r ^ ((p : ℝ) ^ r) / p) := by
  intro p h hp hh a ρ ha hρ hanti hlt hper _ hrel r hr J
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set α : ℤ → ℝ := fun J => Real.log (a J) with hαdef
  set f : ℤ → ℝ := fun J => Real.log (a J * ρ J ^ ((p : ℝ) ^ r)) with hfdef
  have hα : Antitone α := fun i j hij => Real.log_le_log (ha j) (hanti hij)
  have hpos : ∀ J, 0 < a J * ρ J ^ ((p : ℝ) ^ r) := fun J =>
    mul_pos (ha J) (Real.rpow_pos_of_pos (hρ J) _)
  have hlog : ∀ (J : ℤ) (e : ℝ), Real.log (a J * ρ J ^ e) = α J + e * Real.log (ρ J) := by
    intro J e
    rw [Real.log_mul (ha J).ne' (Real.rpow_pos_of_pos (hρ J) _).ne', Real.log_rpow (hρ J)]
  have hf : ∀ J, f (J + 1) - f J = (α J - α (J + 1)) * ((p : ℝ) ^ ((r : ℤ) - J) - 1) := by
    intro J
    have h1 := congrArg Real.log (hrel J)
    rw [hlog, hlog] at h1
    have h2 : (p : ℝ) ^ r = (p : ℝ) ^ ((r : ℤ) - J) * (p : ℝ) ^ J := by
      rw [← zpow_add₀ hp0.ne', sub_add_cancel, zpow_natCast]
    simp only [hfdef, hlog]
    rw [h2]
    linear_combination (p : ℝ) ^ ((r : ℤ) - J) * h1
  obtain ⟨hL, hR⟩ := window_additive p hp2 r α f hα hf
  have hαper : ∀ J, α (J + h) = α J - Real.log p := by
    intro J
    simp only [hαdef]
    rw [hper, Real.log_div (ha J).ne' hp0.ne']
  have hdiv : f J ≤ f r - Real.log p →
      a J * ρ J ^ ((p : ℝ) ^ r) ≤ a r * ρ r ^ ((p : ℝ) ^ r) / p := by
    intro H
    rw [← Real.log_le_log_iff (hpos J) (div_pos (hpos r) hp0),
      Real.log_div (hpos r).ne' hp0.ne']
    exact H
  have hr0 : α r ≤ α 0 := hα (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (hpos J) (hpos r)]
    change f J ≤ f r
    rcases le_or_gt J r with hJ | hJ
    · have := hL J hJ
      have := hα hJ
      linarith
    · have := hR J hJ
      have := hα (show (r : ℤ) + 1 ≤ J from hJ)
      linarith
  · intro hJ
    rw [← Real.log_lt_log_iff (hpos J) (hpos r)]
    change f J < f r
    have h1 := hL J (by omega)
    have h2 : α (-1) ≤ α J := hα (by omega)
    have h3 : α 0 < α (-1) := by
      apply Real.log_lt_log (ha 0)
      have h4 := hlt
      have h5 := hper (-1)
      rw [show (-1 : ℤ) + h = (h : ℤ) - 1 by ring] at h5
      rw [h5, mul_div_cancel₀ _ hp0.ne'] at h4
      exact h4
    linarith
  · intro hJ
    apply hdiv
    have h1 := hL J (by omega)
    have h2 : α (-h) ≤ α J := hα hJ
    have h3 := hαper (-h)
    rw [neg_add_cancel] at h3
    linarith
  · intro hJ
    apply hdiv
    have h1 := hR J (by omega)
    have h2 : α J ≤ α (h + h + h) := hα (by omega)
    have h3 := hαper (h + h)
    have h4 := hαper h
    have h5 : α h ≤ α (r + 1) := hα (by omega)
    linarith
end GlobalTheory.PMonE
