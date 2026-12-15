-- Prove2me | solution 1 for Tao2026ADMM.periodic_not_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:02:19.115992+00:00
-- url     : https://prove2.me/submissions/03a5df19-39ee-4996-8cbc-80400080f9cc

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {α : Type*} [TopologicalSpace α] [T2Space α] {N : ℕ} (hN : 1 < N)
    (s : ℕ → α) (hs : IsExactPeriod N s) : ¬ ∃ L, Tendsto s atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hp : ∀ j k : ℕ, s (j + k * N) = s j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih => rw [show j + (k + 1) * N = (j + k * N) + N by ring, hs.1, ih]
  have hj : ∀ j, s j = L := by
    intro j
    have ht : Tendsto (fun k : ℕ => j + k * N) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => ?_⟩
      nlinarith
    have h2 := hL.comp ht
    have h3 : (s ∘ fun k : ℕ => j + k * N) = fun _ => s j := by
      funext k; exact hp j k
    rw [h3] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  exact hs.2 1 one_pos hN ((hj 1).trans (hj 0).symm)


