-- Prove2me | solution 1 for Cycbp.stable_adj_of_oddWalk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:41:41.889428+00:00
-- url     : https://prove2.me/submissions/85b567fc-e19a-4255-9658-caefac39d03c

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_12.hex_8c.Thm_Cycbp_stable_bip
import Theorems.hex_69.hex_96.Thm_Cycbp_stable_clique_half
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open Cycbp
universe u

theorem solution {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    (heven : Even k) {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hxy : x ≠ y) (w : S.Walk x y) (hw : Odd w.length) :
    S.Adj x y := by
  classical
  obtain ⟨s, hcross, hsz⟩ := stable_bip hk hk4 heven hst hconn hcard hc hcyc
  by_cases hall : ∀ u v, S.Adj u v → s u ≠ s v
  · let C : S.Coloring Bool := SimpleGraph.Coloring.mk s (fun {u v} h => hall u v h)
    have h1 := (C.odd_length_iff_not_congr w).mp hw
    have hne : s x ≠ s y := by
      intro e
      have : C x = s x := rfl
      have : C y = s y := rfl
      simp_all
    exact hcross x y hxy hne
  · push Not at hall
    obtain ⟨z, z', hzz, hs⟩ := hall
    set b := s z with hb
    -- side `!b` is a clique
    have hcl1 : ∀ y y', s y = !b → s y' = !b → y ≠ y' → S.Adj y y' := fun y y' hy hy' hyy =>
      stable_clique_half hk4 heven hst s hcross hsz rfl hs.symm hzz hy hy' hyy
    -- side `!b` has two distinct vertices
    have h2 : 2 ≤ (Finset.univ.filter (fun v => s v = !b)).card := by
      have := hsz (!b); omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter (fun v => s v = !b)).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    have hadj12 := hcl1 y1 y2 hy1 hy2 hy12
    have hcl2 : ∀ y y', s y = b → s y' = b → y ≠ y' → S.Adj y y' := fun y y' hy hy' hyy =>
      stable_clique_half hk4 heven hst s hcross hsz hy1 hy2 hadj12
        (by rw [hy, Bool.not_not]) (by rw [hy', Bool.not_not]) hyy
    by_cases hsxy : s x = s y
    · cases hbx : s x <;> cases hbb : b
      · exact hcl2 x y (by rw [hbx, hbb]) (by rw [← hsxy, hbx, hbb]) hxy
      · exact hcl1 x y (by rw [hbx, hbb]; rfl) (by rw [← hsxy, hbx, hbb]; rfl) hxy
      · exact hcl1 x y (by rw [hbx, hbb]; rfl) (by rw [← hsxy, hbx, hbb]; rfl) hxy
      · exact hcl2 x y (by rw [hbx, hbb]) (by rw [← hsxy, hbx, hbb]) hxy
    · exact hcross x y hxy hsxy
