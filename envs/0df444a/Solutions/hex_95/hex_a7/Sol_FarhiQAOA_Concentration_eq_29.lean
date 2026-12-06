-- Prove2me | solution 1 for FarhiQAOA.Concentration.eq_29
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:20:40.249239+00:00
-- url     : https://prove2.me/submissions/6ac73f26-7e37-4ec0-aeae-a98bd4b3b5a4

import Mathlib
import Definitions.hex_a6.hex_8d.Def_FarhiQAOA_Concentration_Setting

open FarhiQAOA.Concentration

namespace FarhiQAOAEq29

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j k : Fin n)

/-- `ball m`: vertices reachable from `{j, k}` in at most `m` steps. -/
def ball : ℕ → Finset (Fin n)
  | 0 => {j, k}
  | m + 1 => ball m ∪ Finset.univ.filter fun u => ∃ w ∈ ball m, G.Adj w u

lemma ball_mono_succ (m : ℕ) : ball G j k m ⊆ ball G j k (m + 1) := by
  intro x hx; simp only [ball, Finset.mem_union]; exact Or.inl hx

lemma ball_mono {m m' : ℕ} (h : m ≤ m') : ball G j k m ⊆ ball G j k m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ball_mono_succ G j k _)

lemma adj_mem_ball {m : ℕ} {w u : Fin n} (hw : w ∈ ball G j k m) (h : G.Adj w u) :
    u ∈ ball G j k (m + 1) := by
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨w, hw, h⟩

lemma walk_mem_ball {t : Fin n} (ht : t ∈ ball G j k 0) :
    ∀ {u : Fin n} (w : G.Walk u t), u ∈ ball G j k w.length
  | _, .nil => ht
  | _, .cons h w => by
      rw [SimpleGraph.Walk.length_cons]
      exact adj_mem_ball G j k (walk_mem_ball ht w) h.symm

lemma mem_ball_of_edist {t u : Fin n} (ht : t ∈ ball G j k 0) {p : ℕ}
    (h : G.edist u t ≤ (p : ℕ∞)) : u ∈ ball G j k p := by
  have hne : G.edist u t ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  rw [← hw] at h
  exact ball_mono G j k (by exact_mod_cast h) (walk_mem_ball G j k ht w)

lemma exists_parent {m : ℕ} {u : Fin n} (hu : u ∈ ball G j k (m + 1) \ ball G j k m) :
    ∃ w ∈ ball G j k m, G.Adj w u := by
  rw [Finset.mem_sdiff] at hu
  obtain ⟨hu1, hu2⟩ := hu
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
  rcases hu1 with h | h
  · exact absurd h hu2
  · exact h

lemma filter_card_le (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) {u w : Fin n}
    {S : Finset (Fin n)} (hwu : G.Adj u w) (hw : w ∈ S) :
    ((G.neighborFinset u).filter (· ∉ S)).card ≤ b + 1 := by
  have hwN : w ∈ G.neighborFinset u := by simpa using hwu
  have hs : (G.neighborFinset u).filter (· ∉ S) ⊆ (G.neighborFinset u).erase w := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.2 ⟨?_, hx.1⟩
    rintro rfl; exact hx.2 hw
  have := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hwN, SimpleGraph.card_neighborFinset_eq_degree] at this
  have := hdeg u
  omega

/-- Layer `m + 1` of the ball. -/
def layer (m : ℕ) : Finset (Fin n) := ball G j k (m + 1) \ ball G j k m

lemma layer_succ_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (m : ℕ) :
    (layer G j k (m + 1)).card ≤ (b + 1) * (layer G j k m).card := by
  have hsub : layer G j k (m + 1) ⊆ (layer G j k m).biUnion
      fun u => (G.neighborFinset u).filter (· ∉ ball G j k (m + 1)) := by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := exists_parent G j k hx
    have hx2 := (Finset.mem_sdiff.1 hx).2
    have hwm : w ∉ ball G j k m := fun h => hx2 (adj_mem_ball G j k h hwx)
    exact Finset.mem_biUnion.2 ⟨w, Finset.mem_sdiff.2 ⟨hw, hwm⟩, by simp [hwx, hx2]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ u ∈ layer G j k m, ((G.neighborFinset u).filter (· ∉ ball G j k (m + 1))).card
      ≤ ∑ _u ∈ layer G j k m, (b + 1) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨w, hw, hwu⟩ := exists_parent G j k hu
        exact filter_card_le G b hdeg hwu.symm (ball_mono_succ G j k m hw)
    _ = (b + 1) * (layer G j k m).card := by simp [mul_comm]

lemma layer_zero_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (hjk : G.Adj j k) :
    (layer G j k 0).card ≤ 2 * (b + 1) := by
  have hsub : layer G j k 0 ⊆ ((G.neighborFinset j).filter (· ∉ ball G j k 0)) ∪
      ((G.neighborFinset k).filter (· ∉ ball G j k 0)) := by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := exists_parent G j k hx
    have hx2 := (Finset.mem_sdiff.1 hx).2
    have hw' : w = j ∨ w = k := by simpa [ball] using hw
    rcases hw' with rfl | rfl
    · exact Finset.mem_union_left _ (by simp [hwx, hx2])
    · exact Finset.mem_union_right _ (by simp [hwx, hx2])
  have h1 := filter_card_le G b hdeg hjk (S := ball G j k 0) (by simp [ball])
  have h2 := filter_card_le G b hdeg hjk.symm (S := ball G j k 0) (by simp [ball])
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma ball_succ_card (m : ℕ) :
    (ball G j k (m + 1)).card = (ball G j k m).card + (layer G j k m).card := by
  rw [layer, Finset.card_sdiff_of_subset (ball_mono_succ G j k m)]
  have := Finset.card_le_card (ball_mono_succ G j k m)
  omega

lemma layer_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (hjk : G.Adj j k) (m : ℕ) :
    (layer G j k m).card ≤ 2 * (b + 1) ^ (m + 1) := by
  induction m with
  | zero => simpa using layer_zero_card G j k b hdeg hjk
  | succ m ih =>
    calc (layer G j k (m + 1)).card ≤ (b + 1) * (layer G j k m).card :=
          layer_succ_card G j k b hdeg m
      _ ≤ (b + 1) * (2 * (b + 1) ^ (m + 1)) := Nat.mul_le_mul_left _ ih
      _ = 2 * (b + 1) ^ (m + 1 + 1) := by ring

lemma ball_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (hjk : G.Adj j k) (m : ℕ) :
    b * (ball G j k m).card + 2 ≤ 2 * (b + 1) ^ (m + 1) := by
  induction m with
  | zero =>
    have : (ball G j k 0).card ≤ 2 := by simpa [ball] using Finset.card_le_two (a := j) (b := k)
    have := Nat.mul_le_mul_left b this
    rw [zero_add, pow_one]
    linarith
  | succ m ih =>
    rw [ball_succ_card]
    have hL := layer_card G j k b hdeg hjk m
    calc b * ((ball G j k m).card + (layer G j k m).card) + 2
        = (b * (ball G j k m).card + 2) + b * (layer G j k m).card := by ring
      _ ≤ 2 * (b + 1) ^ (m + 1) + b * (2 * (b + 1) ^ (m + 1)) :=
          Nat.add_le_add ih (Nat.mul_le_mul_left _ hL)
      _ = 2 * (b + 1) ^ (m + 1 + 1) := by ring

/-- Edges at `u` whose other endpoint lies outside `S`. -/
def outEdges (u : Fin n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (edgePairs G).filter fun e => (e.1 = u ∧ e.2 ∉ S) ∨ (e.2 = u ∧ e.1 ∉ S)

lemma outEdges_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) {u w : Fin n}
    {S : Finset (Fin n)} (hwu : G.Adj u w) (hw : w ∈ S) : (outEdges G u S).card ≤ b + 1 := by
  refine le_trans ?_ (filter_card_le G b hdeg hwu hw)
  refine Finset.card_le_card_of_injOn (fun e => if e.1 = u then e.2 else e.1) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, outEdges, edgePairs, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rcases h3 with ⟨rfl, hS⟩ | ⟨rfl, hS⟩
    · simp [h2, hS]
    · have : e.1 ≠ e.2 := ne_of_lt h1
      simp [this, h2.symm, hS]
  · intro a ha c hc hac
    simp only [Finset.mem_coe, outEdges, edgePairs, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha hc
    obtain ⟨⟨ha1, -⟩, ha3⟩ := ha
    obtain ⟨⟨hc1, -⟩, hc3⟩ := hc
    simp only at hac
    obtain ⟨a1, a2⟩ := a
    obtain ⟨c1, c2⟩ := c
    simp only at ha1 hc1 ha3 hc3 hac ⊢
    rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    rw [Fin.lt_def] at ha1 hc1
    rcases ha3 with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases hc3 with ⟨hc, -⟩ | ⟨hc, -⟩ <;>
      split_ifs at hac <;> simp only [Fin.ext_iff] at * <;> omega

/-- Edges with an endpoint in `ball m`. -/
def nearEdges (m : ℕ) : Finset (Fin n × Fin n) :=
  (edgePairs G).filter fun e => e.1 ∈ ball G j k m ∨ e.2 ∈ ball G j k m

lemma nearEdges_card (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (hjk : G.Adj j k) (m : ℕ) :
    (nearEdges G j k m).card ≤ 1 + (b + 1) * (ball G j k m).card := by
  induction m with
  | zero =>
    have hsub : nearEdges G j k 0 ⊆ {(min j k, max j k)} ∪
        (outEdges G j (ball G j k 0) ∪ outEdges G k (ball G j k 0)) := by
      intro e he
      simp only [nearEdges, outEdges, edgePairs, ball, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at he ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      by_cases hin : (e.1 = j ∨ e.1 = k) ∧ (e.2 = j ∨ e.2 = k)
      · left
        obtain ⟨a, b⟩ := e
        simp only at h1 h2 hin ⊢
        rcases hin with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd h1 (lt_irrefl _)
        · simp [min_eq_left h1.le, max_eq_right h1.le]
        · simp [min_eq_right h1.le, max_eq_left h1.le]
        · exact absurd h1 (lt_irrefl _)
      · right
        tauto
    have hb0 : (ball G j k 0).card = 2 := by
      simp [ball, Finset.card_pair hjk.ne]
    rw [hb0]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have hj := outEdges_card G b hdeg hjk (S := ball G j k 0) (by simp [ball])
    have hk := outEdges_card G b hdeg hjk.symm (S := ball G j k 0) (by simp [ball])
    have := (Finset.card_union_le (outEdges G j (ball G j k 0)) (outEdges G k (ball G j k 0)))
    simp only [Finset.card_singleton]
    omega
  | succ m ih =>
    set B := ball G j k m
    set L := layer G j k m
    have hsub : nearEdges G j k (m + 1) ⊆
        nearEdges G j k m ∪ L.biUnion fun u => outEdges G u B := by
      intro e he
      by_cases h : e ∈ nearEdges G j k m
      · exact Finset.mem_union_left _ h
      apply Finset.mem_union_right
      simp only [nearEdges, Finset.mem_filter, not_and, not_or] at he h
      obtain ⟨he1, he2⟩ := he
      obtain ⟨h1, h2⟩ := h he1
      rcases he2 with h3 | h3
      · refine Finset.mem_biUnion.2 ⟨e.1, Finset.mem_sdiff.2 ⟨h3, h1⟩, ?_⟩
        simp only [outEdges, Finset.mem_filter]
        exact ⟨he1, Or.inl ⟨trivial, h2⟩⟩
      · refine Finset.mem_biUnion.2 ⟨e.2, Finset.mem_sdiff.2 ⟨h3, h2⟩, ?_⟩
        simp only [outEdges, Finset.mem_filter]
        exact ⟨he1, Or.inr ⟨trivial, h1⟩⟩
    have hb : (L.biUnion fun u => outEdges G u B).card ≤ (b + 1) * L.card := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ u ∈ L, (outEdges G u B).card ≤ ∑ _u ∈ L, (b + 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨w, hw, hwu⟩ := exists_parent G j k hu
            exact outEdges_card G b hdeg hwu.symm hw
        _ = (b + 1) * L.card := by simp [mul_comm]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [ball_succ_card]
    nlinarith

lemma count_le (b : ℕ) (hdeg : ∀ u, G.degree u ≤ b + 2) (p : ℕ) (hjk : G.Adj j k) :
    b * ((edgePairs G).filter fun e =>
        ¬ Disjoint (lightCone G p j k) (lightCone G p e.1 e.2)).card + 2 ≤
      2 * (b + 1) ^ (2 * p + 2) := by
  have hsub : ((edgePairs G).filter fun e =>
      ¬ Disjoint (lightCone G p j k) (lightCone G p e.1 e.2)) ⊆ nearEdges G j k (2 * p) := by
    intro e he
    simp only [Finset.mem_filter, Finset.not_disjoint_iff] at he
    obtain ⟨he, u, hu, hu'⟩ := he
    simp only [lightCone, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    have h0 : ∀ t ∈ ({j, k} : Finset (Fin n)), t ∈ ball G j k 0 := by
      intro t ht; simpa [ball] using ht
    have key : ∀ x t, t ∈ ({j, k} : Finset (Fin n)) → G.edist u x ≤ (p : ℕ∞) →
        G.edist u t ≤ (p : ℕ∞) → x ∈ ball G j k (2 * p) := by
      intro x t ht hx htu
      refine mem_ball_of_edist G j k (h0 t ht) ?_
      calc G.edist x t ≤ G.edist x u + G.edist u t := SimpleGraph.edist_triangle
        _ ≤ (p : ℕ∞) + p := by rw [SimpleGraph.edist_comm]; exact add_le_add hx htu
        _ = ((2 * p : ℕ) : ℕ∞) := by push_cast; ring
    simp only [nearEdges, Finset.mem_filter]
    refine ⟨he, ?_⟩
    rcases hu with h | h <;> rcases hu' with h' | h'
    · exact Or.inl (key _ j (by simp) h' h)
    · exact Or.inr (key _ j (by simp) h' h)
    · exact Or.inl (key _ k (by simp) h' h)
    · exact Or.inr (key _ k (by simp) h' h)
  have hc := Finset.card_le_card hsub
  have hN := nearEdges_card G j k b hdeg hjk (2 * p)
  have hB := ball_card G j k b hdeg hjk (2 * p)
  set C := ((edgePairs G).filter fun e =>
      ¬ Disjoint (lightCone G p j k) (lightCone G p e.1 e.2)).card
  set X := (b + 1) ^ (2 * p + 1)
  have hX : (b + 1) ^ (2 * p + 2) = (b + 1) * X := by rw [pow_succ]; ring
  rw [hX]
  nlinarith

end FarhiQAOAEq29

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : ℕ) (hv : 3 ≤ v)
    (hdeg : ∀ u, G.degree u ≤ v) (p : ℕ) (j k : Fin n) (hjk : G.Adj j k) :
    (((FarhiQAOA.Concentration.edgePairs G).filter fun e =>
        ¬ Disjoint (FarhiQAOA.Concentration.lightCone G p j k)
          (FarhiQAOA.Concentration.lightCone G p e.1 e.2)).card : ℝ) ≤
      2 * ((((v : ℝ) - 1) ^ (2 * p + 2) - 1) / (((v : ℝ) - 1) - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, v = b + 2 := ⟨v - 2, by omega⟩
  have hb : 1 ≤ b := by omega
  have h := FarhiQAOAEq29.count_le G j k b hdeg p hjk
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) - 1 - 1 := by push_cast; linarith
  rw [mul_div_assoc', le_div_iff₀ hpos]
  have hr : ((b + 2 : ℕ) : ℝ) - 1 - 1 = (b : ℝ) := by push_cast; ring
  have hr2 : ((b + 2 : ℕ) : ℝ) - 1 = ((b + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hr, hr2]
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h' ⊢
  linarith
