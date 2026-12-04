-- Prove2me | solution 1 for ExpanderBIS.Potts.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:46:59.721354+00:00
-- url     : https://prove2.me/submissions/09046b31-c7fe-448e-8a6e-25c294a318dd

import Mathlib
import Definitions.hex_ac.hex_bf.Def_ExpanderBIS_Potts_Setting

open Finset

namespace L14

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Outer vertex boundary `N(S) \ S`. -/
def bd (S : Finset V) : Finset V :=
  univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, G.Adj x y)

/-- A connected `S ∋ v` inside `A` lies in any `T ∋ v` closed under `A`-adjacency. -/
lemma subset_of_closed (S T A : Finset V) (v : V) (hS : (G.induce (S : Set V)).Connected)
    (hv : v ∈ S) (hvT : v ∈ T) (hSA : S ⊆ A)
    (hT : ∀ x ∈ T, ∀ y ∈ A, G.Adj x y → y ∈ T) : S ⊆ T := by
  have key : ∀ (a b : (S : Set V)), (G.induce (S : Set V)).Walk a b → a.1 ∈ T → b.1 ∈ T := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h p ih =>
      intro ha
      apply ih
      exact hT _ ha _ (hSA (by simpa using (Subtype.prop _))) (by simpa using h)
  intro x hx
  obtain ⟨p⟩ := hS.preconnected ⟨v, by simpa using hv⟩ ⟨x, by simpa using hx⟩
  exact key _ _ p hvT

lemma exists_adj (S : Finset V) (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ #S)
    (x : V) (hx : x ∈ S) : ∃ y ∈ S, G.Adj x y := by
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := S) (by omega) x
  obtain ⟨p⟩ := hS.preconnected ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ c _ h _ =>
    exact ⟨c.1, by simpa using c.2, by simpa using h⟩

lemma card_bd_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ #S) :
    #(bd G S) ≤ (Δ - 1) * #S := by
  have hsub : bd G S ⊆ S.biUnion (fun x => G.neighborFinset x \ S) := by
    intro y hy
    simp only [bd, mem_filter, mem_univ, true_and] at hy
    obtain ⟨hyS, x, hx, hxy⟩ := hy
    exact mem_biUnion.2 ⟨x, hx, by simp [hyS, hxy]⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := exists_adj G S hS h2 x hx
  have h1 : 1 ≤ #(G.neighborFinset x ∩ S) :=
    card_pos.2 ⟨y, by simp [hy, hxy]⟩
  have := card_sdiff_add_card_inter (G.neighborFinset x) S
  have := hdeg x
  rw [← G.card_neighborFinset_eq_degree] at this
  omega

/-- Galvin–Kahn weighted count. -/
lemma weighted_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : V) (F : Finset (Finset V))
    (hF : ∀ S ∈ F, v ∈ S ∧ (G.induce (S : Set V)).Connected) :
    ∑ S ∈ F, p ^ #S * (1 - p) ^ #(bd G S) ≤ 1 := by
  set n := Fintype.card V
  let w : Finset V → ℝ := fun A => p ^ #A * (1 - p) ^ (n - #A)
  let U : Finset V → Finset V := fun S => univ \ (S ∪ bd G S)
  let fam : Finset V → Finset (Finset V) := fun S => (U S).powerset.image (S ∪ ·)
  have hw0 : ∀ A, 0 ≤ w A := fun A => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hdisjSb : ∀ S, Disjoint S (bd G S) := fun S => by
    rw [disjoint_left]; intro a ha hb; simp [bd] at hb; exact hb.1 ha
  have hfam : ∀ S, ∑ A ∈ fam S, w A = p ^ #S * (1 - p) ^ #(bd G S) := by
    intro S
    rw [sum_image]
    · have hU : #(U S) + #S + #(bd G S) = n := by
        have := card_sdiff_add_card_eq_card (subset_univ (S ∪ bd G S))
        rw [card_union_of_disjoint (hdisjSb S), card_univ] at this
        simp only [U]; omega
      have : ∀ B ∈ (U S).powerset, w (S ∪ B) =
          p ^ #S * (1 - p) ^ #(bd G S) * (p ^ #B * (1 - p) ^ (#(U S) - #B)) := by
        intro B hB
        rw [mem_powerset] at hB
        have hdj : Disjoint S B := by
          rw [disjoint_left]; intro a ha hb
          have := hB hb; simp [U] at this; exact this.1 ha
        have hBc := card_le_card hB
        simp only [w]
        rw [card_union_of_disjoint hdj,
          show n - (#S + #B) = #(bd G S) + (#(U S) - #B) by omega, pow_add, pow_add]
        ring
      rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow]
      simp
    · intro B hB B' hB' h
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hB hB'
      have hdj : ∀ C ⊆ U S, Disjoint S C := fun C hC => by
        rw [disjoint_left]; intro a ha hb
        have := hC hb; simp [U] at this; exact this.1 ha
      have h' : S ∪ B = S ∪ B' := h
      ext a
      constructor
      · intro ha
        have : a ∈ S ∪ B' := h' ▸ mem_union_right _ ha
        rcases mem_union.1 this with h1 | h1
        · exact absurd h1 (disjoint_right.1 (hdj B hB) ha)
        · exact h1
      · intro ha
        have : a ∈ S ∪ B := h' ▸ mem_union_right _ ha
        rcases mem_union.1 this with h1 | h1
        · exact absurd h1 (disjoint_right.1 (hdj B' hB') ha)
        · exact h1
  -- membership in `fam S` gives closure of `S` inside `A`
  have hmem : ∀ S A, A ∈ fam S → S ⊆ A ∧ ∀ x ∈ S, ∀ y ∈ A, G.Adj x y → y ∈ S := by
    intro S A hA
    simp only [fam, mem_image, mem_powerset] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    refine ⟨subset_union_left, fun x hx y hy hxy => ?_⟩
    by_contra hyS
    rcases mem_union.1 hy with h1 | h1
    · exact hyS h1
    · have := hB h1
      simp only [U, mem_sdiff, mem_univ, mem_union, true_and, not_or] at this
      exact this.2 (by simp [bd, hyS]; exact ⟨x, hx, hxy⟩)
  have hpd : (F : Set (Finset V)).PairwiseDisjoint fam := by
    intro S hS S' hS' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨hvS, hcS⟩ := hF S hS
    obtain ⟨hvS', hcS'⟩ := hF S' hS'
    obtain ⟨h1, h2⟩ := hmem S A hA
    obtain ⟨h1', h2'⟩ := hmem S' A hA'
    exact hne (Subset.antisymm (subset_of_closed G S S' A v hcS hvS hvS' h1 h2')
      (subset_of_closed G S' S A v hcS' hvS' hvS h1' h2))
  calc ∑ S ∈ F, p ^ #S * (1 - p) ^ #(bd G S)
      = ∑ S ∈ F, ∑ A ∈ fam S, w A := sum_congr rfl fun S _ => (hfam S).symm
    _ = ∑ A ∈ F.biUnion fam, w A := (sum_biUnion hpd).symm
    _ ≤ ∑ A ∈ (univ : Finset V).powerset, w A :=
        sum_le_sum_of_subset_of_nonneg (by intro A _; simp) (fun A _ _ => hw0 A)
    _ = 1 := by
        simp only [w, n, ← card_univ]
        rw [sum_pow_mul_eq_add_pow]; simp

lemma exp_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    1 ≤ Real.exp 1 * (1 - 1 / (Δ : ℝ)) ^ (Δ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, Δ = m + 1 := ⟨Δ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.add_one_le_exp 0 |>.trans_eq' (by norm_num) |>.trans (by simp)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : Real.exp (-1 / m) ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
    have h := Real.add_one_le_exp (1 / m)
    have hpos : 0 < Real.exp (1 / m) := Real.exp_pos _
    rw [show (-1 / (m : ℝ)) = -(1 / m) by ring, Real.exp_neg]
    push_cast
    rw [show (1 : ℝ) - 1 / (m + 1) = 1 / (1 / m + 1) by field_simp; ring]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h
  have := pow_le_pow_left₀ (Real.exp_pos _).le hq m
  rw [← Real.exp_nat_mul, show (m : ℝ) * (-1 / m) = -1 by field_simp] at this
  calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

end L14

open L14 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (v : V) (t : ℕ) :
    (#((Finset.univ : Finset (Finset V)).filter
      (fun S => v ∈ S ∧ #S = t ∧ (G.induce (S : Set V)).Connected)) : ℝ) ≤
      (Real.exp 1 * (Δ : ℝ)) ^ t := by
  set F := (Finset.univ : Finset (Finset V)).filter
      (fun S => v ∈ S ∧ #S = t ∧ (G.induce (S : Set V)).Connected) with hFdef
  have hmemF : ∀ S ∈ F, v ∈ S ∧ #S = t ∧ (G.induce (S : Set V)).Connected := by
    intro S hS; simpa [F] using hS
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  rcases Nat.lt_or_ge t 2 with ht | ht
  · have hcard : #F ≤ 1 := by
      rw [card_le_one]
      intro S hS S' hS'
      obtain ⟨h1, h2, -⟩ := hmemF S hS
      obtain ⟨h1', h2', -⟩ := hmemF S' hS'
      interval_cases t
      · simp at h2; simp [h2] at h1
      · rw [card_eq_one] at h2 h2'
        obtain ⟨a, rfl⟩ := h2; obtain ⟨b, rfl⟩ := h2'
        simp at h1 h1'; simp [← h1, ← h1']
    have : (1 : ℝ) ≤ (Real.exp 1 * Δ) ^ t := one_le_pow₀ (by nlinarith)
    exact (by exact_mod_cast hcard : (#F : ℝ) ≤ 1).trans this
  set p : ℝ := 1 / Δ
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one (by linarith)]; exact hΔr
  have hq0 : 0 ≤ 1 - p := by linarith
  have hw := weighted_le G p hp0 hp1 v F (fun S hS => ⟨(hmemF S hS).1, (hmemF S hS).2.2⟩)
  set c : ℝ := p ^ t * (1 - p) ^ ((Δ - 1) * t)
  have hc : (#F : ℝ) * c ≤ 1 := by
    refine le_trans ?_ hw
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨-, h2, h3⟩ := hmemF S hS
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one hq0 (by linarith) (by
      have := card_bd_le G Δ hdeg S h3 (by omega); rw [h2] at this; exact this)
  have hkey : 1 ≤ (Real.exp 1 * Δ) ^ t * c := by
    have hpΔ : (Δ : ℝ) * p = 1 := by simp [p]; field_simp
    have : (Real.exp 1 * Δ) ^ t * c = (Real.exp 1 * (1 - p) ^ (Δ - 1)) ^ t := by
      simp only [c, pow_mul, ← mul_pow]
      congr 1
      calc Real.exp 1 * Δ * (p * (1 - p) ^ (Δ - 1))
          = Real.exp 1 * (Δ * p) * (1 - p) ^ (Δ - 1) := by ring
        _ = _ := by rw [hpΔ, mul_one]
    rw [this]
    exact one_le_pow₀ (exp_bound Δ hΔ)
  have hF0 : (0 : ℝ) ≤ #F := by positivity
  have hE : (0 : ℝ) ≤ (Real.exp 1 * Δ) ^ t := by positivity
  calc (#F : ℝ) ≤ #F * ((Real.exp 1 * Δ) ^ t * c) := le_mul_of_one_le_right hF0 hkey
    _ = (Real.exp 1 * Δ) ^ t * (#F * c) := by ring
    _ ≤ (Real.exp 1 * Δ) ^ t * 1 := mul_le_mul_of_nonneg_left hc hE
    _ = _ := mul_one _
