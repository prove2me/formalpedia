-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.capacity_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:28:38.106572+00:00
-- url     : https://prove2.me/submissions/6f5483ad-01e2-42dd-be44-5a288804fe1e

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (c : ℝ) (hc : 0 < c) (s t : ℕ) :
    -- multiply every capacity by c > 0 (e.g. to clear a common denominator)
    let Gc : Network := ⟨G.vertices, G.arcs.map fun e => ⟨e.tail, e.head, c * e.capacity⟩⟩
    -- cuts scale by c ...
    (∀ X : Finset ℕ, cut Gc X = c * cut G X) ∧
    -- ... so validity and minimum s-t sink sides are unchanged ...
    (Gc.Valid ↔ G.Valid) ∧
    (∀ X : Finset ℕ, OptimalPair Gc s t X ↔ OptimalPair G s t X) ∧
    -- ... and a flow-cut answer for G scales to one for Gc with the same shore
    (∀ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X →
      FlowCutAnswer Gc s t (fun i => c * flow i) X) := by
  intro Gc
  have hcut : ∀ X : Finset ℕ, cut Gc X = c * cut G X := by
    intro X
    unfold cut weight
    simp only [Gc, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have hval : Gc.Valid ↔ G.Valid := by
    constructor
    · intro h e he
      have := h ⟨e.tail, e.head, c * e.capacity⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
      refine ⟨this.1, this.2.1, ?_⟩
      have h3 : 0 ≤ c * e.capacity := this.2.2
      exact nonneg_of_mul_nonneg_right (by linarith) hc
    · intro h e he
      simp only [Gc, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨(h e' he').1, (h e' he').2.1, mul_nonneg hc.le (h e' he').2.2⟩
  have hside : ∀ X, PairSide Gc s t X ↔ PairSide G s t X := fun X => Iff.rfl
  have hopt : ∀ X, OptimalPair Gc s t X ↔ OptimalPair G s t X := by
    intro X
    unfold OptimalPair
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hside X).1 h1, fun Y hY => ?_⟩
      have := h2 Y ((hside Y).2 hY)
      rw [hcut, hcut] at this
      exact le_of_mul_le_mul_left this hc
    · rintro ⟨h1, h2⟩
      refine ⟨(hside X).2 h1, fun Y hY => ?_⟩
      rw [hcut, hcut]
      exact mul_le_mul_of_nonneg_left (h2 Y ((hside Y).1 hY)) hc.le
  refine ⟨hcut, hval, hopt, ?_⟩
  intro flow X h
  obtain ⟨hV, hs, ht, hst, hX, hb, hcons, hv⟩ := h
  have hlen : Gc.arcs.length = G.arcs.length := by simp [Gc]
  have hdiv : ∀ v, divergence Gc (fun i => c * flow i) v = c * divergence G flow v := by
    intro v
    unfold divergence
    rw [mul_sum]
    refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
    intro i
    simp only [Network.incidence, finCongr_apply, Fin.coe_cast, List.get_eq_getElem]
    simp only [Gc, List.getElem_map]
    split_ifs <;> ring
  refine ⟨hval.2 hV, hs, ht, hst, (hside X).2 hX, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < G.arcs.length := hlen ▸ hi
    have e1 : Gc.arcs[i]!.capacity = c * G.arcs[i]!.capacity := by
      simp [Gc, getElem!_def, List.getElem?_eq_getElem hi']
    rw [e1]
    exact ⟨mul_nonneg hc.le (hb i hi').1, mul_le_mul_of_nonneg_left (hb i hi').2 hc.le⟩
  · intro v hv' hvs hvt
    rw [hdiv, hcons v hv' hvs hvt, mul_zero]
  · rw [hdiv, hv, hcut]
