-- Prove2me | solution 1 for ForcedGapPS.Methods.linear_solve
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:18:24.994035+00:00
-- url     : https://prove2.me/submissions/2f2f0815-0b4c-4107-95bf-1d853b28e9e8

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

theorem solution {M N : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod 2)) (σ : Fin M → ZMod 2)
    (h : H.rank = M ∨ ∃ f : Fin N → ZMod 2, H *ᵥ f = σ) :
    ∃ e : Fin N → ZMod 2, H *ᵥ e = σ := by
  rcases h with h | h
  · have htop : LinearMap.range H.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank, h, Module.finrank_fin_fun]
    have : σ ∈ LinearMap.range H.mulVecLin := by rw [htop]; trivial
    obtain ⟨e, he⟩ := this
    exact ⟨e, he⟩
  · exact h
