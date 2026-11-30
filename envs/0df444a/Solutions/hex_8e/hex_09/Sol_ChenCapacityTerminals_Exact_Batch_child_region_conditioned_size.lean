-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.child_region_conditioned_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:01.726149+00:00
-- url     : https://prove2.me/submissions/a4af61db-7719-4ef7-a8b2-e84e34c3cdd8

import Theorems.hex_fa.hex_cc.Thm_ChenCapacityTerminals_Exact_Batch_one_group_single_flow
import Theorems.hex_d2.hex_54.Thm_ChenCapacityTerminals_Exact_Batch_restriction_conditioned_network

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (q : ℕ) (hq : q ∈ G.vertices) (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {q})
    (U : ℝ) (hU : 0 ≤ U) (b : ℕ → ℕ) (hb : ∀ v ∈ G.vertices, v ≠ q → 1 + indegree G v ≤ b v)
    (η : ℝ) (hη : 0 < η) (hcond : Conditioned G q b η) :
    -- the restriction to a region B (arcs with heads in B, external tails redirected to q)
    let Rst : Finset ℕ → Network := fun B => ⟨insert q B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else q, e.head, e.capacity⟩)⟩
    -- the region B returned by the one-flow computation of Lemma 3.1 ...
    ∃ B : Finset ℕ, B ⊆ G.vertices \ {q} ∧
      (∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) ∧
      -- ... yields a child network that is conditioned at the same rate ...
      Conditioned (Rst B) q b η ∧
      -- ... and whose size is at most 1 + (U / η) j for its j = |J ∩ B| surviving labels
      ((Rst B).size : ℝ) ≤ 1 + U / η * (J ∩ B).card := by
  intro Rst
  obtain ⟨val, g, B, -, -, -, hBV, -, hBmin, -, hmass⟩ :=
    Batch.one_group_single_flow G hV hloop q hq J hJ U hU
  have hqB : q ∉ B := fun h => (mem_sdiff.mp (hBV h)).2 (mem_singleton_self q)
  have hBV' : B ⊆ G.vertices := fun x hx => (mem_sdiff.mp (hBV hx)).1
  have hbB : ∀ v ∈ B, 1 + indegree G v ≤ b v := fun v hv =>
    hb v (hBV' hv) (fun h => hqB (h ▸ hv))
  obtain ⟨-, hcondB, hsize⟩ :=
    Batch.restriction_conditioned_network G hV q B hqB hBV' b hbB η hcond
  refine ⟨B, hBV, hBmin, hcondB, ?_⟩
  have h1 : ((Rst B).size : ℝ) ≤ 1 + (mass b B : ℝ) := by exact_mod_cast hsize
  have h2 := hmass b η hη hcond
  linarith
