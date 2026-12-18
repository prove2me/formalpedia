-- Prove2me | solution 1 for IdentifyControl.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:46.636895+00:00
-- url     : https://prove2.me/submissions/232e9875-4900-4017-ae79-611a4a0d1795

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

open IdentifyControl

theorem solution {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (C : Set ((E → ℝ) → ℝ)) (hC : IsNonDegenerate X C) (S : Finset E)
    (hS : IsControlling X C S) : IsIdentifying X S := by
  intro x hx x' hx' hxx
  by_contra hno
  push_neg at hno
  have hsum : ∀ γ : E → ℝ, ∑ e ∈ S, γ e * x e = ∑ e ∈ S, γ e * x' e := by
    intro γ
    exact Finset.sum_congr rfl (fun e he => by rw [hno e he])
  obtain ⟨c, hc, hcx⟩ := hC x hx x' hx' hxx
  obtain ⟨γ, hγ⟩ := hS c hc x hx
  obtain ⟨γ', hγ'⟩ := hS c hc x' hx'
  have h1 := hγ x' hx'
  have h2 := hγ' x hx
  rw [hsum γ] at h1
  rw [hsum γ'] at h2
  exact hcx (le_antisymm (by linarith) (by linarith))
