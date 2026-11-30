-- Prove2me | solution 1 for SPGT.S58.saturates_of_all_choices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:57:37.486138+00:00
-- url     : https://prove2.me/submissions/0b98d52c-8bd1-466c-915a-dc3ebc98401a

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem S58g_ip_rev {V : Type*} (G : SimpleGraph V) (p : List V) (h : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, ?_⟩
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := h.2.2 ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega

theorem S58g_rung_rev {W V : Type*} (G : SimpleGraph V) (S : W → W → Set V) (N : W → Set V)
    (u v : W) (hS : S u v = S v u) (L : List V) (h : IsRung G S N u v L) :
    IsRung G S N v u L.reverse := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨S58g_ip_rev G L h1, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hS]; exact h2 z (List.mem_reverse.mp hz)
  · rw [List.head?_reverse]; exact h4 z (List.mem_reverse.mp hz)
  · rw [List.getLast?_reverse]; exact h3 z (List.mem_reverse.mp hz)

theorem S58g_upd_choice {W V : Type*} [DecidableEq W] (G : SimpleGraph V) (J : SimpleGraph W)
    (S : W → W → Set V) (N : W → Set V) (hsym : ∀ u v, J.Adj u v → S u v = S v u)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R) (a b : W) (hab : J.Adj a b)
    (L : List V) (hL : IsRung G S N a b L) :
    IsChoiceOfRungs J G S N (fun x y => if x = a ∧ y = b then L else if x = b ∧ y = a then L.reverse
      else R x y) := by
  have hne : a ≠ b := hab.ne
  intro x y hxy
  by_cases h1 : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [and_self, if_true, show ¬ (y = x ∧ x = y) from fun h => hne h.2, if_false]
    refine ⟨hL, ?_⟩
    simp [hne.symm]
  · by_cases h2 : x = b ∧ y = a
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [h1, if_false, and_self, if_true]
      refine ⟨S58g_rung_rev G S N y x (hsym y x hab) L hL, ?_⟩
      simp
    · simp only [h1, h2, if_false]
      have h1' : ¬ (y = a ∧ x = b) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (y = b ∧ x = a) := fun h => h1 ⟨h.2, h.1⟩
      simp only [h1', h2', if_false]
      exact hR x y hxy

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) (X : Set V)
    (hall : ∀ R, IsChoiceOfRungs J G S N R → Saturates J (appS R) (appN J R) X) :
    Saturates J S N X := by
  obtain ⟨s1, s2, s3, s4, s5, s6, Rs, hRs, -⟩ := hS
  have hRs' : IsChoiceOfRungs J G S N Rs := fun u v huv => hRs u v huv
  intro u v w huv huw hv hw
  by_contra hvw
  obtain ⟨x, ⟨hxN, hxS⟩, hxX⟩ := Set.not_subset.mp hv
  obtain ⟨x', ⟨hxN', hxS'⟩, hxX'⟩ := Set.not_subset.mp hw
  obtain ⟨Lx, hLx, hxL⟩ := s4 u v huv x hxS
  obtain ⟨Lx', hLx', hxL'⟩ := s4 u w huw x' hxS'
  have hhx : Lx.head? = some x := (hLx.2.2.1 x hxL).mp hxN
  have hhx' : Lx'.head? = some x' := (hLx'.2.2.1 x' hxL').mp hxN'
  have huw' : u ≠ w := huw.ne
  have huv' : u ≠ v := huv.ne
  let R1 := fun x y => if x = u ∧ y = v then Lx else if x = v ∧ y = u then Lx.reverse else Rs x y
  have hR1 : IsChoiceOfRungs J G S N R1 := S58g_upd_choice G J S N s1 Rs hRs' u v huv Lx hLx
  let R2 := fun x y => if x = u ∧ y = w then Lx' else if x = w ∧ y = u then Lx'.reverse else R1 x y
  have hR2 : IsChoiceOfRungs J G S N R2 := S58g_upd_choice G J S N s1 R1 hR1 u w huw Lx' hLx'
  have e1 : R2 u v = Lx := by
    simp only [R2, R1, hvw, and_false, if_false, true_and, and_self, if_true,
      show ¬ (u = w) from huw', false_and]
  have e2 : R2 u w = Lx' := by simp [R2]
  have hsat := hall R2 hR2 u v w huv huw
  apply hvw
  apply hsat
  · intro hsub
    exact hxX (hsub ⟨⟨v, huv, by rw [e1]; exact hhx⟩, by show x ∈ R2 u v; rw [e1]; exact hxL⟩)
  · intro hsub
    exact hxX' (hsub ⟨⟨w, huw, by rw [e2]; exact hhx'⟩, by show x' ∈ R2 u w; rw [e2]; exact hxL'⟩)
