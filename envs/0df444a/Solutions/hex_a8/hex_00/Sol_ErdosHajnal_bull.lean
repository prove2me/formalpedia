-- Prove2me | solution 1 for ErdosHajnal.bull
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T01:16:33.174936+00:00
-- url     : https://prove2.me/submissions/50438977-0b07-4354-9847-4fcd3a19a251

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph
import Theorems.hex_e5.hex_8f.Thm_ErdosHajnal_bull_narrow
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open SimpleGraph
open scoped BigOperators

namespace BullReduction

/-- Every induced subgraph is colorable with its clique number. -/
def Perfect {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).Colorable (G.induce s).cliqueNum

theorem perfect_colorable {V : Type} [Finite V] {G : SimpleGraph V}
    (h : Perfect G) : G.Colorable G.cliqueNum := by
  have hc := (SimpleGraph.colorable_congr (G.induceUnivIso)).mp (h Set.univ)
  exact SimpleGraph.Colorable.mono (G.cliqueNum_induce_le Set.univ) hc

/-- The product bound uses all color classes, bounded by the maximum stable set. -/
theorem card_le_clique_mul_stable {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.Colorable G.cliqueNum) :
    Fintype.card V ≤ Gᶜ.cliqueNum * G.cliqueNum := by
  classical
  obtain ⟨C⟩ := h
  have hf : ∀ b ∈ (Finset.univ : Finset (Fin G.cliqueNum)),
      (Finset.univ.filter (fun v : V => C v = b)).card ≤ Gᶜ.cliqueNum := by
    intro b _
    apply SimpleGraph.IsClique.card_le_cliqueNum
    rw [SimpleGraph.isClique_compl]
    intro x hx y hy _
    have hx' : C x = b := (Finset.mem_filter.mp hx).2
    have hy' : C y = b := (Finset.mem_filter.mp hy).2
    exact fun hadj => C.valid hadj (hx'.trans hy'.symm)
  simpa using Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin G.cliqueNum)))
    (f := fun v => C v) (fun _ _ => Finset.mem_univ _) Gᶜ.cliqueNum hf

theorem perfect_square_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Perfect G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      Fintype.card V ≤ s.card ^ 2 := by
  have hp := card_le_clique_mul_stable G (perfect_colorable h)
  by_cases hc : Gᶜ.cliqueNum ≤ G.cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    refine ⟨s, Or.inl hs.isClique, ?_⟩
    rw [hs.card_eq, pow_two]
    exact hp.trans (Nat.mul_le_mul_right _ hc)
  · obtain ⟨s, hs⟩ := Gᶜ.exists_isNClique_cliqueNum
    refine ⟨s, Or.inr hs.isClique, ?_⟩
    rw [hs.card_eq, pow_two]
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge hc))

theorem perfect_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Perfect G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨s, hs, hsq⟩ := perfect_square_bound G h
  refine ⟨s, hs, ?_⟩
  have hsq' : (Fintype.card V : ℝ) ≤ (s.card : ℝ) ^ 2 := by exact_mod_cast hsq
  rw [← Real.sqrt_eq_rpow]
  calc
    Real.sqrt (Fintype.card V : ℝ) ≤ Real.sqrt ((s.card : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hsq'
    _ = (s.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Paper's narrowness, using finsets to enumerate all induced perfect graphs. -/
def Narrow {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    (∀ s : Finset V, Perfect (G.induce (s : Set V)) → ∑ v ∈ s, w v ≤ 1) →
    ∑ v : V, (w v)^2 ≤ 1

theorem perfect_empty {V : Type} (G : SimpleGraph V) :
    Perfect (G.induce (↑(∅ : Finset V) : Set V)) := by
  intro s
  have : IsEmpty (↑(∅ : Finset V) : Set V) :=
    ⟨fun v => by simpa using v.property⟩
  have : IsEmpty s := ⟨fun v => isEmptyElim v.val⟩
  exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

theorem exists_max_perfect {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ s : Finset V, Perfect (G.induce (s : Set V)) ∧
      ∀ t : Finset V, Perfect (G.induce (t : Set V)) → t.card ≤ s.card := by
  classical
  let P : Finset (Finset V) := Finset.univ.filter (fun s => Perfect (G.induce (s : Set V)))
  have hp : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, perfect_empty G⟩⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image P Finset.card hp
  exact ⟨s, (Finset.mem_filter.mp hs).2,
    fun t ht => hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

theorem narrow_large_perfect {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Narrow G) :
    ∃ s : Finset V, Perfect (G.induce (s : Set V)) ∧
      Fintype.card V ≤ s.card ^ 2 := by
  classical
  obtain ⟨s, hs, hm⟩ := exists_max_perfect G
  refine ⟨s, hs, ?_⟩
  by_cases hz : s.card = 0
  · have hw := h (fun _ => 2) (fun _ => by norm_num) (by
      intro t ht
      have ht0 : t.card = 0 := by have := hm t ht; omega
      simp [Finset.card_eq_zero.mp ht0])
    have hn : (Fintype.card V : ℝ) * 4 ≤ 1 := by norm_num at hw ⊢; simpa using hw
    have hzero : Fintype.card V = 0 := by
      by_contra hnz
      have hpos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnz)
      linarith
    simp [hz, hzero]
  · have hp : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hw := h (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) (by
      intro t ht
      have hb : (t.card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hm t ht
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hp]
      exact hb)
    have hw' : (Fintype.card V : ℝ) / (s.card : ℝ)^2 ≤ 1 := by
      simpa [div_pow, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hw
    have hn := (div_le_one (sq_pos_of_pos hp)).mp hw'
    exact_mod_cast hn

/-- The complement of an induced simple graph is the induced complement. -/
theorem compl_induce_eq {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext a b
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

theorem lift_clique {V : Type} (G : SimpleGraph V) (s : Finset V)
    (t : Finset (↑s : Set V)) (ht : (G.induce (↑s : Set V)).IsClique t) :
    G.IsClique (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.isClique_induce_iff] at ht
  simpa only [Finset.coe_map, Function.Embedding.coeFn_mk] using ht

theorem narrow_quarter {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Narrow G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  obtain ⟨p, hp, hn⟩ := narrow_large_perfect G h
  obtain ⟨t, ht, hsize⟩ := perfect_half (G.induce (↑p : Set V)) hp
  let s : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s, ?_, ?_⟩
  · rcases ht with ht | ht
    · exact Or.inl (lift_clique G p t ht)
    · rw [compl_induce_eq] at ht
      exact Or.inr (lift_clique Gᶜ p t ht)
  · have hn' : (Fintype.card V : ℝ) ≤ (p.card : ℝ)^2 := by exact_mod_cast hn
    have hsqrt : Real.sqrt (Fintype.card V : ℝ) ≤ (p.card : ℝ) := by
      calc
        _ ≤ Real.sqrt ((p.card : ℝ)^2) := Real.sqrt_le_sqrt hn'
        _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)
    rw [← show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num,
      Real.rpow_mul (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [s, Finset.card_map]
    have hcard : Fintype.card (↑p : Set V) = p.card := by simp
    rw [hcard, ← Real.sqrt_eq_rpow] at hsize
    exact (Real.sqrt_le_sqrt hsqrt).trans hsize


end BullReduction

open ErdosHajnal

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (hfree : ¬ bullGraph ⊴ G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) :=
  BullReduction.narrow_quarter G (bull_narrow G hfree)

#print axioms solution
