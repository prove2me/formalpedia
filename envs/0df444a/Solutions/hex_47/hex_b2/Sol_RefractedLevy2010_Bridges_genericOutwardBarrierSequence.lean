-- Prove2me | solution 1 for RefractedLevy2010.Bridges.genericOutwardBarrierSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:16.661937+00:00
-- url     : https://prove2.me/submissions/6eff5907-dbf2-4a08-8284-667a9e651c4a

import Mathlib
open Filter Set
open scoped Topology
noncomputable section

theorem solution (Bₗ Bᵤ : Set ℝ) (hₗ : Bₗ.Countable) (hᵤ : Bᵤ.Countable)
    (l a : ℝ) : ∃ ε : ℕ → ℝ, StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n,0<ε n ∧ l-ε n ∉ Bₗ ∧ a+ε n ∉ Bᵤ := by
  let Bad := (fun e : ℝ => l-e) ⁻¹' Bₗ ∪ (fun e : ℝ => a+e) ⁻¹' Bᵤ
  have hBad : Bad.Countable := (hₗ.preimage (fun x y h => by linarith)).union
    (hᵤ.preimage (fun x y h => by linarith))
  have hD : Dense Badᶜ := Set.Countable.dense_compl ℝ hBad
  obtain ⟨e,he,hB,hl⟩ := hD.exists_seq_strictAnti_tendsto (0:ℝ)
  refine ⟨e,he,hl,fun n => ⟨(hB n).1,?_,?_⟩⟩
  · exact fun H => (hB n).2 (Or.inl H)
  · exact fun H => (hB n).2 (Or.inr H)
