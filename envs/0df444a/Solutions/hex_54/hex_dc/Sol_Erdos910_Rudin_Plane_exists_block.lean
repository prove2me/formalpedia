-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:45:00.29432+00:00
-- url     : https://prove2.me/submissions/91b3f27b-5476-450d-8472-2134c7502843

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_19.hex_e1.Def_Rudin_Continuum_BlockSec
import Theorems.hex_37.hex_0e.Thm_Erdos910_Rudin_Plane_exists_block_strip

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) := by
  obtain ⟨W, u, v, g, h1, h2, h3, h4, h5, h6, -⟩ := exists_block_strip U hy₀ h1 h12 h2 hε
  exact ⟨W, u, v, g, h1, h2, h3, h4, h5, h6⟩
