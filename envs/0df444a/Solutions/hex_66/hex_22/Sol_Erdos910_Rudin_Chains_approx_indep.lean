-- Prove2me | solution 1 for Erdos910.Rudin.Chains.approx_indep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.708305+00:00
-- url     : https://prove2.me/submissions/0f0b48e7-07dd-43c2-b508-3cb15a512148

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_4b.hex_f5.Thm_Erdos910_Rudin_Chains_StepNum_indep

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem InRun.good_right {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x' :=
  h.imp And.right And.right

theorem Good.bounds {L m : ℕ} {x : ℝ} (hmL : m + 2 ≤ L) (h : Good L m x) :
    1 ≤ x ∧ x ≤ (L : ℝ) - 1 := by
  have : (m : ℝ) + 2 ≤ L := by exact_mod_cast hmL
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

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
theorem solution (d : ℕ) : ∀ s x x' y, InRun (stages S₀ s).L (stages S₀ s).m x x' →
    (x, y) ∈ approx S₀ s d → (x', y) ∈ approx S₀ s d := by
  induction d with
  | zero =>
    intro s x x' y hxx h
    obtain ⟨-, h2⟩ := (hxx.good_right).bounds (stages S₀ s).lt
    obtain ⟨h1, -⟩ := (hxx.good_right).bounds (stages S₀ s).lt
    exact ⟨⟨by linarith, by linarith⟩, h.2⟩
  | succ d ih =>
    intro s x x' y hxx h
    obtain ⟨N, u, k, hn, hM⟩ := (isStep_stepOf S₀ s).stepNum (stages S₀ s).lt
    rw [approx_succ, hM] at h ⊢
    exact hn.indep (approx_subset_rect S₀ _ _) (ih (s + 1)) hxx h
