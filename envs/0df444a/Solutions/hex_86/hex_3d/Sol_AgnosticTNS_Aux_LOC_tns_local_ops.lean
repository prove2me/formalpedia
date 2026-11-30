-- Prove2me | solution 1 for AgnosticTNS.Aux.LOC.tns_local_ops
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:32.726267+00:00
-- url     : https://prove2.me/submissions/47e4c139-c58e-4cf1-a851-8ed0095fb9c9

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS

open AgnosticTNS

theorem solution {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNS d G w) (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hn : ∑ x : Fin n → Fin d, ‖∑ a : Fin n → Fin d, (∏ v, A v (x v) (a v)) * ψ a‖ ^ 2 = 1) :
    (fun i => ∑ a : Fin n → Fin d, (∏ v, A v (i v) (a v)) * ψ a) ∈ TNS d G w := by
  classical
  obtain ⟨⟨φ, rfl⟩, -⟩ := hψ
  refine ⟨⟨fun v b k => ∑ c : Fin d, A v b c * φ v c k, ?_⟩, hn⟩
  funext i
  unfold tnState
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
