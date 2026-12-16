-- Prove2me | solution 1 for Kahana2026.pre_rv_m
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:22:20.861558+00:00
-- url     : https://prove2.me/submissions/679f9f11-531f-48f1-baa0-97ea3d586fec

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (i : I) :
    pre (rv u i) m = ∑ t, peak u i t := by
  unfold pre rv
  rw [Finset.sum_range (fun j => if h : j < m then peak u i (ranking u i ⟨j, h⟩) else 0)]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  exact Equiv.sum_comp (ranking u i) (peak u i)

end Kahana2026

