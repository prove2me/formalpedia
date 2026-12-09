-- Prove2me | solution 1 for Cycbp.inSig_iff_closure
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:57:38.632994+00:00
-- url     : https://prove2.me/submissions/387e43df-5c44-4b1c-b82a-beecb68ee0e2

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester

open Cycbp

theorem solution {k : ℕ} (hk : 5 ≤ k) (X : ℕ) :
    InSig k X ↔ X ∈ AddSubmonoid.closure ({k - 2, k} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  have hc : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    simp only [smul_eq_mul]
    have : ((a * (k - 2) + b * k : ℕ) : ℤ) = (X : ℤ) := by push_cast [hc]; linarith
    exact_mod_cast this
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    simp only [smul_eq_mul] at h
    rw [← h]
    push_cast [hc]
    ring
