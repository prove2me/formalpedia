-- Prove2me | solution 1 for Erdos910.Rudin.Chains.Emb.not_mem_interior_image
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:55.357322+00:00
-- url     : https://prove2.me/submissions/a50e0fd5-a6a7-4968-8efb-0d8e7bb61cdc

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]
theorem solution {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ rect L) {p : ℝ × ℝ} (hp : p ∈ rect L)
    (hq : ∀ ε > 0, ∃ q ∈ rect L, q ∉ A ∧ dist q p < ε) : φ p ∉ interior (φ '' A) := by
  intro hint
  obtain ⟨u, hu, hpre⟩ := _root_.continuousOn_iff'.1 h.cont _ isOpen_interior
  have hpu : p ∈ u := by
    have : p ∈ φ ⁻¹' interior (φ '' A) ∩ rect L := ⟨hint, hp⟩
    rw [hpre] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu p hpu
  obtain ⟨q, hqr, hqA, hqd⟩ := hq ε hε
  have : q ∈ φ ⁻¹' interior (φ '' A) ∩ rect L := by
    rw [hpre]; exact ⟨hball (mem_ball.2 hqd), hqr⟩
  obtain ⟨a, ha, hae⟩ := interior_subset this.1
  exact hqA (h.inj (hA ha) hqr hae ▸ ha)
