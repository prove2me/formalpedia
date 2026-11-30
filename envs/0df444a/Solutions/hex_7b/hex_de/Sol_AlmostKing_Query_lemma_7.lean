-- Prove2me | solution 1 for AlmostKing.Query.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:32.088845+00:00
-- url     : https://prove2.me/submissions/b7bd5f70-be01-4264-b45c-c5c80fc29831

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
import Theorems.hex_90.hex_70.Thm_AlmostKing_Query_theorem_12
import Theorems.hex_79.hex_c0.Thm_AlmostKing_Query_court_selection
open Classical
namespace AlmostKing.Query.L7
open AlmostKing.Query
theorem card_partition {n r : ℕ} (V₀ : Finset (Fin n)) (g : Fin r → Finset (Fin n))
    (h : IsPartition V₀ g) : V₀.card + ∑ i, (g i).card = n := by
  have huniv : (Finset.univ : Finset (Fin n)) = V₀ ∪ Finset.univ.biUnion g := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    exact h.2.2 v
  have hdisj : Disjoint V₀ (Finset.univ.biUnion g) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact h.1 i
  have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint g := by
    intro i _ j _ hij
    exact h.2.1 i j hij
  have := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion hpw] at this
  omega
theorem edgeCount_eq_sum {V : Type*} (E : V → V → Prop) (X Y : Finset V) :
    edgeCount E X Y = ∑ x ∈ X, ∑ y ∈ Y, if E x y then 1 else 0 := by
  unfold edgeCount crossing
  rw [Finset.card_filter, Finset.sum_product]
theorem edgeCount_split {V : Type*} (G : SimpleGraph V) (D : Digraph V)
    (hD : IsOrientation G D) (X Y : Finset V) :
    edgeCount G.Adj X Y = edgeCount D.Adj X Y + edgeCount D.Adj Y X := by
  rw [edgeCount_eq_sum, edgeCount_eq_sum, edgeCount_eq_sum, Finset.sum_comm (s := Y),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have h1 : D.Adj x y → G.Adj x y := hD.2.1 x y
  have h2 : D.Adj y x → G.Adj x y := fun h => (hD.2.1 y x h).symm
  have h3 : G.Adj x y → D.Adj x y ∨ D.Adj y x := hD.2.2 x y
  have h4 : D.Adj x y → ¬ D.Adj y x := hD.1.2 x y
  by_cases a : D.Adj x y <;> by_cases b : D.Adj y x <;> by_cases c : G.Adj x y <;>
    simp_all
theorem lowerReg_of_arc {V : Type*} (G : SimpleGraph V) (D : Digraph V) (hD : IsOrientation G D)
    (κ α ξ p : ℝ) (hp : 0 < p) (hκ : κ ≤ 1 / 4) (hα : 0 < α) (hα8 : α ≤ 1 / 8)
    (hαξ : α < ξ)
    (X Y : Finset V) (ℓ : ℕ) (hX : X.card = ℓ) (hY : Y.card = ℓ) (hℓ : 0 < ℓ)
    (hreg : IsRegular D α p X Y) (hmaj : edgeCount D.Adj Y X ≤ edgeCount D.Adj X Y)
    (hlow : (1 - κ) * p * ℓ * ℓ ≤ (edgeCount G.Adj X Y : ℝ)) :
    IsLowerRegular D.Adj ξ (p / 4) X Y := by
  obtain ⟨hdisj, hXne, hYne, hr⟩ := hreg
  refine ⟨hdisj, hXne, hYne, ?_⟩
  intro X' hX' Y' hY' hX'c hY'c
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsplit := edgeCount_split G D hD X Y
  have hmajr : (edgeCount D.Adj Y X : ℝ) ≤ edgeCount D.Adj X Y := by exact_mod_cast hmaj
  have hsplitr : (edgeCount G.Adj X Y : ℝ) = edgeCount D.Adj X Y + edgeCount D.Adj Y X := by
    exact_mod_cast hsplit
  have hdXY : (1 - κ) * p / 2 ≤ density D.Adj X Y := by
    unfold density
    rw [hX, hY, le_div_iff₀ (by positivity)]
    nlinarith
  have hX'gt : α * X.card < (X'.card : ℝ) := by
    rw [hX] at hX'c ⊢; nlinarith
  have hY'gt : α * Y.card < (Y'.card : ℝ) := by
    rw [hY] at hY'c ⊢; nlinarith
  have hdev := hr X' hX' Y' hY' hX'gt hY'gt
  have hd' : p / 4 ≤ density D.Adj X' Y' := by
    have := (abs_le.mp hdev).1
    nlinarith
  have hX'pos : (0 : ℝ) < X'.card := lt_of_le_of_lt (by positivity) hX'gt
  have hY'pos : (0 : ℝ) < Y'.card := lt_of_le_of_lt (by positivity) hY'gt
  unfold density at hd'
  rw [le_div_iff₀ (by positivity)] at hd'
  have hξ0 : 0 ≤ ξ := le_trans hα.le hαξ.le
  have : (1 - ξ) * (p / 4) * X'.card * Y'.card ≤ p / 4 * (X'.card * Y'.card) := by
    have hprod : 0 ≤ p / 4 * (X'.card * Y'.card) := by positivity
    nlinarith
  linarith
theorem missing_le_irregular {V : Type*} {r : ℕ} (D : Digraph V) (g : Fin r → Finset V)
    (α p : ℝ) : missingPairs (groupGraph D g α p) ≤ irregularPairs D g α p := by
  unfold missingPairs irregularPairs
  let f : Fin r × Fin r → Fin r × Fin r := fun e =>
    if IsRegular D α p (g e.1) (g e.2) then (e.2, e.1) else e
  apply Finset.card_le_card_of_injOn f
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    obtain ⟨hlt, hn1, hn2⟩ := he
    by_cases hr : IsRegular D α p (g e.1) (g e.2)
    · simp only [f, hr, if_true]
      refine ⟨hlt.ne', fun hr2 => ?_⟩
      rcases lt_trichotomy (edgeCount D.Adj (g e.2) (g e.1)) (edgeCount D.Adj (g e.1) (g e.2))
        with h | h | h
      · exact hn1 ⟨hlt.ne, hr, hr2, Or.inl h⟩
      · exact hn1 ⟨hlt.ne, hr, hr2, Or.inr ⟨h.symm, hlt⟩⟩
      · exact hn2 ⟨hlt.ne', hr2, hr, Or.inl h⟩
    · simp only [f, hr, if_false]
      exact ⟨hlt.ne, not_false⟩
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    by_cases hr : IsRegular D α p (g e.1) (g e.2) <;>
      by_cases hr' : IsRegular D α p (g e'.1) (g e'.2) <;>
      simp only [f, hr, hr', if_true, if_false, Prod.ext_iff] at heq
    · exact Prod.ext heq.2 heq.1
    · exfalso; have := he.1; have := he'.1; rw [← heq.1, ← heq.2] at *; exact absurd he.1 (by omega)
    · exfalso; have := he.1; have := he'.1; rw [heq.1, heq.2] at *; exact absurd he'.1 (by omega)
    · exact Prod.ext heq.1 heq.2
end AlmostKing.Query.L7
open AlmostKing.Query
set_option maxHeartbeats 2000000 in
theorem solution : ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 16 →
    ∃ α κ : ℝ, 0 < α ∧ α < 1 ∧ 0 < κ ∧ κ < 1 ∧
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n), IsTemplate κ G →
    ∀ D : Digraph (Fin n), IsOrientation G D →
    ∃ r ℓ L : ℕ, ∃ V₀ : Finset (Fin n),
    ∃ groups A : Fin r → Finset (Fin n),
      IsPartition V₀ groups ∧ (∀ i, (groups i).Nonempty) ∧
      (V₀.card : ℝ) ≤ η * n ∧ (∀ i, (groups i).card = ℓ) ∧
      ⌈1 / η⌉₊ ≤ r ∧ (r : ℝ) ≤ M ∧
      (missingPairs (groupGraph D groups α ((n : ℝ) ^ (-(2 : ℝ) / 3))) : ℝ) ≤
        η * (r : ℝ)^2 ∧
      (∀ i, A i ⊆ groups i ∧ (A i).card = L) ∧
      1 / η ≤ (L : ℝ) ∧ (L : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      ∀ i j, (groupGraph D groups α ((n : ℝ) ^ (-(2 : ℝ) / 3))).Adj i j →
        ∀ Z : Finset (Fin n), Z ⊆ A i → η * L ≤ (Z.card : ℝ) →
          (1 - η) * ℓ ≤ (((outNbhdSet D Z) ∩ groups j).card : ℝ) := by
  intro η hη hη16
  obtain ⟨ξ, K, hξ, hξη, hK, hcs⟩ := court_selection η hη (by linarith)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min η ξ / 2 := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hαξ : α < ξ := by
    have := min_le_right η ξ; rw [hαdef]; linarith
  have hαη : α ≤ η / 2 := by
    have := min_le_left η ξ; rw [hαdef]; linarith
  have hα32 : α ≤ 1 / 32 := by linarith
  have hm : 0 < ⌈1 / η⌉₊ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨μ, hμ, hμ1, M, hmM, N₁, h12⟩ := theorem_12 α hαpos ⌈1 / η⌉₊ hm
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hm hmM
  have hMpos : (0 : ℝ) < M := by linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (min (μ / 2) (1 / (2 * (M : ℝ)))) (1 / 4) := ⟨_, rfl⟩
  have hκμ : κ ≤ μ / 2 := hκdef ▸ le_trans (min_le_left _ _) (min_le_left _ _)
  have hκM : κ ≤ 1 / (2 * (M : ℝ)) := hκdef ▸ le_trans (min_le_left _ _) (min_le_right _ _)
  have hκ4 : κ ≤ 1 / 4 := hκdef ▸ min_le_right _ _
  have hκpos : 0 < κ := by
    rw [hκdef]; apply lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * M * (4 * K + 1) + 1 / (4 * K * η) + M / (4 * K) + 1 := ⟨_, rfl⟩
  have hB1 : 2 * M * (4 * K + 1) ≤ B := by
    have : 0 ≤ 1 / (4 * K * η) := by positivity
    have : 0 ≤ (M : ℝ) / (4 * K) := by positivity
    linarith
  have hB2 : 1 / (4 * K * η) ≤ B := by
    have : 0 ≤ 2 * (M : ℝ) * (4 * K + 1) := by positivity
    have : 0 ≤ (M : ℝ) / (4 * K) := by positivity
    linarith
  have hB3 : (M : ℝ) / (4 * K) < B := by
    have : 0 ≤ 2 * (M : ℝ) * (4 * K + 1) := by positivity
    have : 0 ≤ 1 / (4 * K * η) := by positivity
    linarith
  have hB4 : 1 ≤ B := by
    have : 0 ≤ 2 * (M : ℝ) * (4 * K + 1) := by positivity
    have : 0 ≤ 1 / (4 * K * η) := by positivity
    have : 0 ≤ (M : ℝ) / (4 * K) := by positivity
    linarith
  refine ⟨α, κ, hαpos, by linarith, hκpos, by linarith, (M : ℝ), 4 * K + 1, hMpos, by linarith,
    max N₁ ⌈B ^ 3⌉₊, ?_⟩
  intro n hn G hG D hD
  have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B ^ 3 ≤ (n : ℝ) := Nat.ceil_le.1 (le_trans (le_max_right _ _) hn)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (n : ℝ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := htdef ▸ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htn : (n : ℝ) = t ^ 3 := by
    rw [htdef, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have ht23 : (n : ℝ) ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [htdef, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have htB : B ≤ t := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h ht0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have ht1 : 1 ≤ t := le_trans hB4 htB
  have htt : t ≤ t ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ht0 ht1
  have ht2one : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, (n : ℝ) ^ (-(2 : ℝ) / 3) = p := ⟨_, rfl⟩
  rw [hpdef]
  have hpt : p = 1 / t ^ 2 := by
    rw [← hpdef, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (Nat.cast_nonneg n),
      ht23, one_div]
  have ht2pos : 0 < t ^ 2 := by positivity
  have hp0 : 0 < p := by rw [hpt]; positivity
  have hp1 : p ≤ 1 := by rw [hpt, div_le_one ht2pos]; exact ht2one
  have hUU : IsUpperUniform G μ p := by
    intro X Y hXY hXc hYc
    rw [Fintype.card_fin] at hXc hYc
    have hκn : κ * n ≤ μ * n := by
      have : κ ≤ μ := by linarith
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n)
    have := (hG.2 X Y hXY (by linarith) (by linarith)).2
    rw [hpdef] at this
    have hc : 0 ≤ p * X.card * Y.card :=
      mul_nonneg (mul_nonneg hp0.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    calc (edgeCount G.Adj X Y : ℝ) ≤ (1 + κ) * p * X.card * Y.card := this
      _ = (1 + κ) * (p * X.card * Y.card) := by ring
      _ ≤ (1 + μ) * (p * X.card * Y.card) :=
          mul_le_mul_of_nonneg_right (by linarith) hc
      _ = (1 + μ) * p * X.card * Y.card := by ring
  obtain ⟨k, ℓ, V₀, groups, hmk, hkM, hpart, hne, hcard, hirr, hV0⟩ :=
    h12 p hp0 hp1 n hnN G hUU D hD
  have hcp := AlmostKing.Query.L7.card_partition V₀ groups hpart
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcp
  have hcpr : (V₀.card : ℝ) + k * ℓ = n := by exact_mod_cast hcp
  have hkpos : 0 < k := lt_of_lt_of_le hm hmk
  have hℓpos : 0 < ℓ := by
    have := hne ⟨0, hkpos⟩; rw [← Finset.card_pos, hcard] at this; exact this
  have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkℓ : (n : ℝ) / 2 ≤ k * ℓ := by
    have : α * n ≤ (1 / 32) * n := mul_le_mul_of_nonneg_right hα32 hn0
    linarith
  have hℓr : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hℓbig : (n : ℝ) / (2 * M) ≤ ℓ := by
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right hkM' hℓr
    linarith
  have hκℓ : κ * n ≤ ℓ := by
    calc κ * n ≤ 1 / (2 * M) * n := mul_le_mul_of_nonneg_right hκM hn0
      _ = n / (2 * M) := by ring
      _ ≤ ℓ := hℓbig
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈K / (p / 4)⌉₊ := ⟨_, rfl⟩
  have hKq : K / (p / 4) = 4 * K * t ^ 2 := by rw [hpt]; field_simp
  have hLlo : 4 * K * t ^ 2 ≤ (L : ℝ) := by rw [← hKq]; rw [hLdef]; exact Nat.le_ceil _
  have hLhi : (L : ℝ) < 4 * K * t ^ 2 + 1 := by rw [← hKq, hLdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hLℓ : L ≤ ℓ := by
    have h1 : 2 * M * (4 * K + 1) * t ^ 2 ≤ t ^ 3 := by
      have := mul_le_mul_of_nonneg_right (le_trans hB1 htB) ht2pos.le
      calc 2 * M * (4 * K + 1) * t ^ 2 ≤ t * t ^ 2 := this
        _ = t ^ 3 := by ring
    have h2 : (4 * K + 1) * t ^ 2 ≤ (n : ℝ) / (2 * M) := by
      rw [le_div_iff₀ (by positivity), htn]
      have : (4 * K + 1) * t ^ 2 * (2 * M) = 2 * M * (4 * K + 1) * t ^ 2 := by ring
      linarith
    have : (L : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hrexp : (k : ℝ) < Real.exp L := by
    have h1 : (M : ℝ) < 4 * K * t := by
      have := lt_of_lt_of_le hB3 htB
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    have h2 : 4 * K * t ≤ 4 * K * t ^ 2 := by
      have : 0 ≤ 4 * K := by positivity
      exact mul_le_mul_of_nonneg_left htt this
    have h3 := Real.add_one_le_exp (L : ℝ)
    linarith
  have hLR : ∀ i j, (groupGraph D groups α p).Adj i j →
      IsLowerRegular D.Adj ξ (p / 4) (groups i) (groups j) := by
    intro i j hij
    obtain ⟨hne', hr1, _, hmaj⟩ := hij
    have hlow := (hG.2 (groups i) (groups j) (hpart.2.1 i j hne')
      (by rw [hcard i]; exact hκℓ) (by rw [hcard j]; exact hκℓ)).1
    rw [hcard i, hcard j, hpdef] at hlow
    refine AlmostKing.Query.L7.lowerReg_of_arc G D hD κ α ξ p hp0 hκ4 hαpos (by linarith) hαξ
      (groups i) (groups j) ℓ (hcard i) (hcard j) hℓpos hr1 ?_ hlow
    rcases hmaj with h | h
    · exact h.le
    · exact h.1.ge
  obtain ⟨A, hA, hA4⟩ := hcs (Fin n) D k groups (fun i j => (groupGraph D groups α p).Adj i j)
    (p / 4) (by positivity) (by linarith) hLR L (by rw [hLdef]; exact Nat.le_ceil _)
    (fun i => by rw [hcard i]; exact hLℓ) hrexp
  have hmiss : (missingPairs (groupGraph D groups α p) : ℝ) ≤ η * (k : ℝ) ^ 2 := by
    have h1 : (missingPairs (groupGraph D groups α p) : ℝ) ≤ irregularPairs D groups α p := by
      exact_mod_cast AlmostKing.Query.L7.missing_le_irregular D groups α p
    have h2 : α * (k : ℝ) ^ 2 ≤ η * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨k, ℓ, L, V₀, groups, A, hpart, hne, ?_, hcard, hmk, hkM', hmiss, hA, ?_, ?_, ?_⟩
  · have : α * n ≤ η * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  · have h1 : 1 / η ≤ 4 * K * t := by
      have := le_trans hB2 htB
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ hη]; linarith
    have h2 : 4 * K * t ≤ 4 * K * t ^ 2 := by
      have : 0 ≤ 4 * K := by positivity
      exact mul_le_mul_of_nonneg_left htt this
    linarith
  · rw [ht23]; linarith
  · intro i j hij Z hZ hZc
    have := hA4 i j hij Z hZ hZc
    rwa [hcard j] at this
