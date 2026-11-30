-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.missed_optimum_oracle_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:37.756746+00:00
-- url     : https://prove2.me/submissions/6d41e61a-bb16-4a44-9bed-978e8cca5d37

import Theorems.hex_e3.hex_39.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_network
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the initial terminal h: the oracle's r-to-h shore costs 87 + 2P (343 for P = 128) ...
    cut G (O ⟨G, 0, 1⟩).shore = 87 + 2 * P ∧
    -- ... while every query to a pair vertex returns the rooted optimum 17,
    -- and the returned shore is an optimal rooted sink side
    (∀ i : Fin P, ∀ t ∈ ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ),
      cut G (O ⟨G, 0, t⟩).shore = 17 ∧ OptimalRoot G 0 (O ⟨G, 0, t⟩).shore) := by
  intro e G
  obtain ⟨hV, hpair, -, hh, hhval⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_network P
  have h0 : (0 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl false, mem_univ _, by simp [e]⟩
  have h1 : (1 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl true, mem_univ _, by simp [e]⟩
  refine ⟨?_, fun i t ht => ?_⟩
  · have hQ : (⟨G, 0, 1⟩ : ExactQuery).Valid := ⟨hV, h0, h1, by norm_num⟩
    have hopt : OptimalPair G 0 1 (O ⟨G, 0, 1⟩).shore :=
      flowCutAnswer_optimal G 0 1 _ _ (hO _ hQ).2
    rw [← hhval]
    exact le_antisymm (hopt.2 _ hh.1) (hh.2 _ hopt.1)
  · obtain ⟨hR, hv17⟩ := hpair i
    have htV : t ∈ G.vertices := hR.1.1 ht
    have ht0 : (0 : ℕ) ≠ t := by
      simp only [mem_insert, mem_singleton] at ht; omega
    have hQ : (⟨G, 0, t⟩ : ExactQuery).Valid := ⟨hV, h0, htV, ht0⟩
    have hopt : OptimalPair G 0 t (O ⟨G, 0, t⟩).shore :=
      flowCutAnswer_optimal G 0 t _ _ (hO _ hQ).2
    have hval : cut G (O ⟨G, 0, t⟩).shore = 17 := by
      rw [← hv17]
      exact le_antisymm (hopt.2 _ ⟨hR.1, ht⟩) (hR.2 _ hopt.1.1)
    refine ⟨hval, hopt.1.1, fun Y hY => ?_⟩
    rw [hval, ← hv17]
    exact hR.2 Y hY
