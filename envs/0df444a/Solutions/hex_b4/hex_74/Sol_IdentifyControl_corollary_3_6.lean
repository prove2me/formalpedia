-- Prove2me | solution 1 for IdentifyControl.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:48.182143+00:00
-- url     : https://prove2.me/submissions/3ffd1fac-37f9-4923-bc43-4540ad85e442

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Theorems.hex_f0.hex_92.Thm_IdentifyControl_theorem_3_5

set_option autoImplicit false

open IdentifyControl

theorem solution {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (hX : IsBinary X) (C : Set ((E → ℝ) → ℝ)) (hC : IsNonDegenerate X C) (S : Finset E) :
    IsIdentifying X S ↔ IsControlling X C S := by
  constructor
  · intro hS c _ xstar hxstar
    exact theorem_3_5 X hne hX S hS c (Set.mem_univ c) xstar hxstar
  · intro hS x hx x' hx' hxx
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
