-- Prove2me | solution 1 for Erdos910.Rudin.Chains.approx_noInterval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.570479+00:00
-- url     : https://prove2.me/submissions/3dacfbfd-00f5-48cb-bcb5-8d150757f355

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_ca.hex_a5.Thm_Erdos910_Rudin_Chains_StepNum_noInterval

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ (s d : ℕ) : approx S₀ s (d + 1) = stepOf S₀ s '' approx S₀ (s + 1) d := rfl

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
theorem solution (d : ℕ) : ∀ s x y₁ y₂, Good (stages S₀ s).L (stages S₀ s).m x →
    (∀ y ∈ Icc y₁ y₂, (x, y) ∈ approx S₀ s d) → y₂ - y₁ ≤ (1 / 6 : ℝ) ^ d := by
  induction d with
  | zero =>
    intro s x y₁ y₂ _ h
    rcases lt_or_ge y₂ y₁ with hy | hy
    · simp only [pow_zero]; linarith
    · have h1 := (h y₁ ⟨le_rfl, hy⟩).2
      have h2 := (h y₂ ⟨hy, le_rfl⟩).2
      simp only [pow_zero]
      linarith [h1.1, h2.2]
  | succ d ih =>
    intro s x y₁ y₂ hx h
    obtain ⟨N, u, k, hn, hM⟩ := (isStep_stepOf S₀ s).stepNum (stages S₀ s).lt
    rw [approx_succ, hM] at h
    have hδ : (0 : ℝ) ≤ (1 / 6) ^ d := by positivity
    refine (hn.noInterval (approx_subset_rect S₀ _ _) hδ (ih (s + 1)) hx h).trans ?_
    have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
    rw [pow_succ, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left hδ (by norm_num) hN6
