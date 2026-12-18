-- Prove2me | solution 1 for UnionShapley.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T08:33:18.042674+00:00
-- url     : https://prove2.me/submissions/6b601b5f-d9aa-4555-a9df-8f38074985f1

import Mathlib
import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
open UnionShapley Finset

namespace US23

lemma alt_sum_powerset (M : Finset ℕ) :
    ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card = if M = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := M)
  have : ((∑ S ∈ M.powerset, (-1 : ℤ) ^ S.card : ℤ) : ℝ) = ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card := by
    push_cast
    rfl
  rw [← this, h]
  split_ifs <;> simp

lemma alt_sum (W T : Finset ℕ) (hWT : W ⊆ T) :
    ∑ U ∈ T.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (U.card - W.card)
      = if W = T then 1 else 0 := by
  classical
  have key : ∑ U ∈ T.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (U.card - W.card)
      = ∑ S ∈ (T \ W).powerset, (-1 : ℝ) ^ S.card := by
    refine Finset.sum_nbij' (fun U => U \ W) (fun S => S ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      simp only [mem_filter, mem_powerset] at hU
      exact mem_powerset.2 (sdiff_subset_sdiff hU.1 le_rfl)
    · intro S hS
      simp only [mem_powerset] at hS
      refine mem_filter.2 ⟨mem_powerset.2 (union_subset (hS.trans sdiff_subset) hWT), ?_⟩
      exact subset_union_right
    · intro U hU
      simp only [mem_filter, mem_powerset] at hU
      exact sdiff_union_of_subset hU.2
    · intro S hS
      simp only [mem_powerset] at hS
      exact union_sdiff_cancel_right (disjoint_of_subset_left hS disjoint_sdiff_self_left)
    · intro U hU
      simp only [mem_filter, mem_powerset] at hU
      rw [card_sdiff_of_subset hU.2]
  rw [key, alt_sum_powerset]
  congr 1
  · simp only [sdiff_eq_empty_iff_subset, eq_iff_iff]
    exact ⟨fun h => Finset.Subset.antisymm hWT h, fun h => h ▸ le_rfl⟩

lemma alt_sum' (A U : Finset ℕ) (hAU : A ⊆ U) :
    ∑ W ∈ U.powerset.filter (fun W => A ⊆ W), (-1 : ℝ) ^ (U.card - W.card)
      = if U = A then 1 else 0 := by
  classical
  have key : ∀ W ∈ U.powerset.filter (fun W => A ⊆ W),
      (-1 : ℝ) ^ (U.card - W.card)
        = (-1 : ℝ) ^ (U.card - A.card) * (-1 : ℝ) ^ (W.card - A.card) := by
    intro W hW
    simp only [mem_filter, mem_powerset] at hW
    have h1 : A.card ≤ W.card := card_le_card hW.2
    have h2 : W.card ≤ U.card := card_le_card hW.1
    have : U.card - A.card = (U.card - W.card) + (W.card - A.card) := by omega
    rw [this, pow_add, mul_assoc, ← pow_add]
    rw [show (W.card - A.card) + (W.card - A.card) = 2 * (W.card - A.card) by ring, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, alt_sum A U hAU]
  by_cases h : A = U
  · subst h; simp
  · rw [if_neg h, if_neg (fun hc : U = A => h hc.symm)]
    ring

lemma powerset_filter_subset {T U : Finset ℕ} (hU : U ⊆ T) :
    T.powerset.filter (fun W => W ⊆ U) = U.powerset := by
  ext W
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.trans hU, h⟩⟩

lemma sum_dividend (v : Game) (T : Finset ℕ) :
    ∑ U ∈ T.powerset, dividend v U = v T := by
  classical
  have h1 : ∀ U ∈ T.powerset, dividend v U
      = ∑ W ∈ T.powerset, (if W ⊆ U then (-1 : ℝ) ^ (U.card - W.card) * v W else 0) := by
    intro U hU
    rw [← Finset.sum_filter, powerset_filter_subset (mem_powerset.1 hU)]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ W ∈ T.powerset,
      ∑ U ∈ T.powerset, (if W ⊆ U then (-1 : ℝ) ^ (U.card - W.card) * v W else 0)
        = (if W = T then v W else 0) := by
    intro W hW
    rw [← Finset.sum_filter, ← Finset.sum_mul, alt_sum W T (mem_powerset.1 hW)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' T.powerset T (fun W => v W)]
  simp

lemma dividend_unanimity {A : Finset ℕ} (hA : A.Nonempty) (U : Finset ℕ) :
    dividend (unanimity A) U = if U = A then 1 else 0 := by
  classical
  by_cases hAU : A ⊆ U
  · have h1 : dividend (unanimity A) U
        = ∑ W ∈ U.powerset.filter (fun W => A ⊆ W), (-1 : ℝ) ^ (U.card - W.card) := by
      rw [dividend, Finset.sum_filter]
      refine Finset.sum_congr rfl fun W hW => ?_
      show (-1 : ℝ) ^ (U.card - W.card) * (if A.Nonempty ∧ A ⊆ W then (1 : ℝ) else 0) = _
      by_cases h : A ⊆ W <;> simp [h, hA]
    rw [h1, alt_sum' A U hAU]
  · have h1 : dividend (unanimity A) U = 0 := by
      rw [dividend]
      refine Finset.sum_eq_zero fun W hW => ?_
      have hw : ¬ A ⊆ W := fun h => hAU (h.trans (mem_powerset.1 hW))
      show (-1 : ℝ) ^ (U.card - W.card) * (if A.Nonempty ∧ A ⊆ W then (1 : ℝ) else 0) = 0
      simp [hw]
    rw [h1, if_neg (fun h : U = A => hAU (h ▸ le_rfl))]

lemma sum_supersets (N U : Finset ℕ) (hUN : U ⊆ N) (f : ℕ → ℝ) :
    ∑ T ∈ N.powerset.filter (fun T => U ⊆ T), f T.card
      = ∑ k ∈ range (N.card - U.card + 1), ((N.card - U.card).choose k : ℝ) * f (U.card + k) := by
  classical
  have key : ∑ T ∈ N.powerset.filter (fun T => U ⊆ T), f T.card
      = ∑ S ∈ (N \ U).powerset, f (U.card + S.card) := by
    refine Finset.sum_nbij' (fun T => T \ U) (fun S => S ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact mem_powerset.2 (sdiff_subset_sdiff hT.1 le_rfl)
    · intro S hS
      simp only [mem_powerset] at hS
      refine mem_filter.2 ⟨mem_powerset.2 (union_subset (hS.trans sdiff_subset) hUN), ?_⟩
      exact subset_union_right
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact sdiff_union_of_subset hT.2
    · intro S hS
      simp only [mem_powerset] at hS
      exact union_sdiff_cancel_right (disjoint_of_subset_left hS disjoint_sdiff_self_left)
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      rw [card_sdiff_of_subset hT.2]
      congr 1
      have := card_le_card hT.2
      omega
  rw [key, Finset.sum_powerset_apply_card (fun m => f (U.card + m)), card_sdiff_of_subset hUN]
  exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]

noncomputable def pOf (n u : ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n - u + 1), ((n - u).choose k : ℝ) * β (u + k)

def Weights (ψ : PlayerValue) (N : Finset ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ (v : Game) (i : ℕ), i ∈ N →
    ψ N v i = ∑ T ∈ N.powerset.filter (fun T => i ∈ T), β T.card * (v T - v (T.erase i))

lemma representation {ψ : PlayerValue} {N : Finset ℕ} {β : ℕ → ℝ} (h : Weights ψ N β)
    (v : Game) (i : ℕ) (hi : i ∈ N) :
    ψ N v i = ∑ U ∈ N.powerset.filter (fun U => i ∈ U), pOf N.card U.card β * dividend v U := by
  classical
  have step2 : ∀ T : Finset ℕ, i ∈ T → v T - v (T.erase i)
      = ∑ U ∈ T.powerset.filter (fun U => i ∈ U), dividend v U := by
    intro T hiT
    have hsplit := Finset.sum_filter_add_sum_filter_not T.powerset (fun U => i ∈ U) (dividend v)
    have h1 : T.powerset.filter (fun U => ¬ i ∈ U) = (T.erase i).powerset := by
      ext U
      simp only [mem_filter, mem_powerset, subset_erase]
    rw [h1, sum_dividend, sum_dividend] at hsplit
    linarith
  calc ψ N v i
      = ∑ T ∈ N.powerset.filter (fun T => i ∈ T),
          β T.card * ∑ U ∈ T.powerset.filter (fun U => i ∈ U), dividend v U := by
        rw [h v i hi]
        exact Finset.sum_congr rfl fun T hT => by rw [step2 T (mem_filter.1 hT).2]
    _ = ∑ T ∈ N.powerset.filter (fun T => i ∈ T), ∑ U ∈ N.powerset.filter (fun U => i ∈ U),
          (if U ⊆ T then β T.card * dividend v U else 0) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTN : T ⊆ N := mem_powerset.1 (mem_filter.1 hT).1
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun U _ => rfl
        ext U
        simp only [mem_filter, mem_powerset]
        exact ⟨fun hU => ⟨⟨hU.1.trans hTN, hU.2⟩, hU.1⟩, fun hU => ⟨hU.2, hU.1.2⟩⟩
    _ = ∑ U ∈ N.powerset.filter (fun U => i ∈ U), ∑ T ∈ N.powerset.filter (fun T => i ∈ T),
          (if U ⊆ T then β T.card * dividend v U else 0) := Finset.sum_comm
    _ = ∑ U ∈ N.powerset.filter (fun U => i ∈ U), pOf N.card U.card β * dividend v U := by
        refine Finset.sum_congr rfl fun U hU => ?_
        obtain ⟨hUN, hiU⟩ := mem_filter.1 hU
        have hUN' : U ⊆ N := mem_powerset.1 hUN
        rw [← Finset.sum_filter]
        have hset : (N.powerset.filter (fun T => i ∈ T)).filter (fun T => U ⊆ T)
            = N.powerset.filter (fun T => U ⊆ T) := by
          ext T
          simp only [mem_filter, mem_powerset]
          exact ⟨fun hT => ⟨hT.1.1, hT.2⟩, fun hT => ⟨⟨hT.1, hT.2 hiU⟩, hT.2⟩⟩
        rw [hset, ← Finset.sum_mul, sum_supersets N U hUN' β]
        rfl

lemma null_of_unanimity {A : Finset ℕ} (hA : A.Nonempty) (N : Finset ℕ) {j : ℕ} (hjN : j ∈ N)
    (hjA : j ∉ A) : IsNullPlayer N (unanimity A) j := by
  refine ⟨hjN, fun T hT => ?_⟩
  show (if A.Nonempty ∧ A ⊆ insert j T then (1 : ℝ) else 0)
      = if A.Nonempty ∧ A ⊆ T then (1 : ℝ) else 0
  have : A ⊆ insert j T ↔ A ⊆ T := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.1 (h hx) with rfl | hx'
      · exact absurd hx hjA
      · exact hx'
    · exact fun h => h.trans (Finset.subset_insert j T)
  simp [this]

lemma unanimity_restrict (ψ : PlayerValue) (hout : PlayerNullOut ψ) {A : Finset ℕ}
    (hA : A.Nonempty) :
    ∀ (n : ℕ) (N : Finset ℕ), (N \ A).card = n → A ⊆ N → ∀ i, i ∈ A →
      ψ N (unanimity A) i = ψ A (unanimity A) i := by
  intro n
  induction n with
  | zero =>
    intro N hc hAN i hi
    have : N = A :=
      Finset.Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hc)) hAN
    rw [this]
  | succ n ih =>
    intro N hc hAN i hi
    obtain ⟨j, hj⟩ : (N \ A).Nonempty := card_pos.1 (by omega)
    obtain ⟨hjN, hjA⟩ := mem_sdiff.1 hj
    have hAe : A ⊆ N.erase j := fun x hx =>
      mem_erase.2 ⟨fun h => hjA (h ▸ hx), hAN hx⟩
    have hie : i ∈ (N.erase j) := hAe hi
    have h1 := hout N (unanimity A) i j (null_of_unanimity hA N hjN hjA) hie
    have h2 : ((N.erase j) \ A).card = n := by
      have : (N.erase j) \ A = (N \ A).erase j := by
        ext x
        simp only [mem_sdiff, mem_erase]
        tauto
      rw [this, card_erase_of_mem hj, hc]
      rfl
    rw [h1, ← ψ.is_local, ih (N.erase j) h2 hAe i hi]

/-- The game that only the coalition `{0}` is worth something in. -/
noncomputable def badGame : Game :=
  ⟨fun T => if 0 ∈ T ∧ 1 ∉ T then 1 else 0, by simp⟩

lemma badGame_apply (T : Finset ℕ) : badGame T = if 0 ∈ T ∧ 1 ∉ T then 1 else 0 := rfl

lemma part_b :
    ¬ (∀ p : ℕ → ℝ, ((∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1) →
      ∃ ψ' : PlayerValue, IsConsistentSemivalue ψ' ∧
        PlayerDividendRepresentation ψ' p) := by
  classical
  intro hall
  obtain ⟨ψ, ⟨hsemi, -⟩, hrep⟩ :=
    hall (fun t => if t = 1 then 1 else if t = 2 then 2 else 0)
      ⟨fun t _ => by split_ifs <;> norm_num, by norm_num⟩
  have h0 : (0 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
  -- the representation side
  have hfil : ({0, 1} : Finset ℕ).powerset.filter (fun T => 0 ∈ T)
      = {({0} : Finset ℕ), ({0, 1} : Finset ℕ)} := by decide
  have hd1 : dividend badGame {0} = 1 := by
    have hp : ({0} : Finset ℕ).powerset = insert ∅ {({0} : Finset ℕ)} := by decide
    rw [dividend, hp, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [badGame_apply, show (∅ : Finset ℕ).card = 0 from rfl,
      show ({0} : Finset ℕ).card = 1 from rfl]
  have hd2 : dividend badGame {0, 1} = -1 := by
    have hp : ({0, 1} : Finset ℕ).powerset
        = insert ∅ (insert {0} (insert {1} {({0, 1} : Finset ℕ)})) := by decide
    rw [dividend, hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [badGame_apply, show (∅ : Finset ℕ).card = 0 from rfl,
      show ({0} : Finset ℕ).card = 1 from rfl, show ({1} : Finset ℕ).card = 1 from rfl,
      show ({0, 1} : Finset ℕ).card = 2 from rfl]
  have hrep0 := hrep {0, 1} badGame 0 h0
  rw [hfil, Finset.sum_insert (by decide), Finset.sum_singleton, hd1, hd2] at hrep0
  norm_num at hrep0
  -- the semivalue side
  obtain ⟨β, hβ0, -, hβ⟩ := hsemi {0, 1} ⟨0, h0⟩
  rw [hβ badGame 0 h0, hfil, Finset.sum_insert (by decide), Finset.sum_singleton] at hrep0
  have e1 : badGame {0} - badGame (({0} : Finset ℕ).erase 0) = 1 := by
    have : ({0} : Finset ℕ).erase 0 = ∅ := by decide
    rw [this]
    norm_num [badGame_apply]
  have e2 : badGame {0, 1} - badGame (({0, 1} : Finset ℕ).erase 0) = 0 := by
    have : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
    rw [this]
    norm_num [badGame_apply]
  rw [e1, e2] at hrep0
  have hc1 : ({0} : Finset ℕ).card = 1 := by decide
  have hc2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hc1, hc2] at hrep0
  have hb1 : 0 ≤ β 1 := hβ0 1 le_rfl (by rw [hc2]; norm_num)
  norm_num at hrep0
  linarith

lemma part_a (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    ∃ p : ℕ → ℝ, (∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1 ∧ PlayerDividendRepresentation ψ p := by
  classical
  obtain ⟨hsemi, hout⟩ := hψ
  have getβ : ∀ N : Finset ℕ, N.Nonempty → ∃ β : ℕ → ℝ,
      (∀ t, 1 ≤ t → t ≤ N.card → 0 ≤ β t) ∧
      (∑ t ∈ Finset.Icc 1 N.card, ((N.card - 1).choose (t - 1) : ℝ) * β t) = 1 ∧
      Weights ψ N β := hsemi
  set p : ℕ → ℝ := fun u => ψ (Finset.range u) (unanimity (Finset.range u)) 0 with hpdef
  have keyA : ∀ (N : Finset ℕ) (β : ℕ → ℝ), Weights ψ N β → ∀ U : Finset ℕ, U ⊆ N → ∀ i, i ∈ U →
      pOf N.card U.card β = ψ U (unanimity U) i := by
    intro N β hβ U hUN i hi
    have hUne : U.Nonempty := ⟨i, hi⟩
    have h1 := representation hβ (unanimity U) i (hUN hi)
    have h2 : ∀ W ∈ N.powerset.filter (fun W => i ∈ W),
        pOf N.card W.card β * dividend (unanimity U) W
          = pOf N.card W.card β * (if W = U then (1 : ℝ) else 0) := by
      intro W _
      rw [dividend_unanimity hUne W]
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single U] at h1
    · rw [if_pos rfl, mul_one] at h1
      exact h1.symm.trans (unanimity_restrict ψ hout hUne (N \ U).card N rfl hUN i hi)
    · intro W _ hWU
      rw [if_neg hWU, mul_zero]
    · intro hnot
      exact absurd (mem_filter.2 ⟨mem_powerset.2 hUN, hi⟩) hnot
  have keyB : ∀ (N : Finset ℕ) (β : ℕ → ℝ), Weights ψ N β → ∀ U : Finset ℕ, U ⊆ N → ∀ i, i ∈ U →
      pOf N.card U.card β = p U.card := by
    intro N β hβ U hUN i hi
    have hu1 : 1 ≤ U.card := card_pos.2 ⟨i, hi⟩
    obtain ⟨βW, -, -, hβW⟩ := getβ (U ∪ Finset.range U.card) ⟨i, mem_union_left _ hi⟩
    have e1 := keyA _ βW hβW U Finset.subset_union_left i hi
    have e2 := keyA _ βW hβW (Finset.range U.card) Finset.subset_union_right 0 (mem_range.2 hu1)
    rw [card_range] at e2
    exact (keyA N β hβ U hUN i hi).trans (e1.symm.trans e2)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨β, hβ0, -, hβ⟩ := getβ (Finset.range t) ⟨0, mem_range.2 ht⟩
    have hk := keyB (Finset.range t) β hβ (Finset.range t) le_rfl 0 (mem_range.2 ht)
    rw [card_range] at hk
    have hpOf : pOf t t β = β t := by simp [pOf]
    rw [← hk, hpOf]
    exact hβ0 t ht (by rw [card_range])
  · obtain ⟨β, -, hnorm, hβ⟩ := getβ (Finset.range 1) ⟨0, by simp⟩
    have hk := keyB (Finset.range 1) β hβ (Finset.range 1) le_rfl 0 (by simp)
    rw [card_range] at hk hnorm
    have hpOf : pOf 1 1 β = β 1 := by simp [pOf]
    rw [← hk, hpOf]
    simpa using hnorm
  · intro N v i hi
    obtain ⟨β, -, -, hβ⟩ := getβ N ⟨i, hi⟩
    rw [representation hβ v i hi]
    refine Finset.sum_congr rfl fun U hU => ?_
    obtain ⟨hUN, hiU⟩ := mem_filter.1 hU
    rw [keyB N β hβ U (mem_powerset.1 hUN) i hiU]

end US23

open US23 in
theorem solution (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    (∃ p : ℕ → ℝ, (∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1 ∧
      PlayerDividendRepresentation ψ p) ∧
    ¬ (∀ p : ℕ → ℝ, ((∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1) →
      ∃ ψ' : PlayerValue, IsConsistentSemivalue ψ' ∧
        PlayerDividendRepresentation ψ' p) :=
  ⟨part_a ψ hψ, part_b⟩
