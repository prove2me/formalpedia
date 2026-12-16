-- Prove2me | solution 1 for Prove2MeErdosHajnalSetMappingUpperBound.matching_sufficient_condition
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:59:59.547804+00:00
-- url     : https://prove2.me/submissions/ec02a65f-bf3e-48e7-9c4b-37c34c505a4a

import Definitions.hex_57.hex_3c.Def_Prove2MeErdosHajnalSetMappingUpperBound
import Mathlib

namespace EHSSol

open Finset

variable {n q : ℕ}

def Missing (h : ℕ) (χ : Finset (Fin n) → Fin q) (Y : Finset (Fin n)) (c : Fin q) : Prop :=
  ∀ A ⊆ Y, A.card ≤ h - 2 → χ A ≠ c

instance decMissing (h : ℕ) (χ : Finset (Fin n) → Fin q) (Y : Finset (Fin n)) (c : Fin q) :
    Decidable (Missing h χ Y c) := by
  unfold Missing; infer_instance

def Req (q : ℕ) (T : Finset (Fin n)) : Finset (Fin n × Fin q) := (univ \ T) ×ˢ univ

/-- Small sets of "type `i`" over the facet `T`. -/
def S (h : ℕ) (T : Finset (Fin n)) (i : Fin n) : Finset (Finset (Fin n)) :=
  (T.powerset.filter (fun B => B.card + 1 ≤ h - 2)).image (insert i)

def allowed (h : ℕ) (T : Finset (Fin n)) (R : Finset (Fin n × Fin q)) (A : Finset (Fin n)) :
    Finset (Fin q) :=
  univ.filter (fun c => ∀ i, i ∉ T → (i, c) ∈ R → i ∈ A → A ⊆ insert i T → A.card ≤ h - 2 → False)

theorem mem_S {h : ℕ} {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) {A : Finset (Fin n)} :
    A ∈ S h T i ↔ i ∈ A ∧ A ⊆ insert i T ∧ A.card ≤ h - 2 := by
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    rw [mem_filter, mem_powerset] at hB
    have hiB : i ∉ B := fun h => hi (hB.1 h)
    refine ⟨mem_insert_self _ _, insert_subset_insert _ hB.1, ?_⟩
    rw [card_insert_of_notMem hiB]; exact hB.2
  · rintro ⟨h1, h2, h3⟩
    refine mem_image.2 ⟨A.erase i, mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩, insert_erase h1⟩
    · intro x hx
      have := h2 (mem_of_mem_erase hx)
      rcases mem_insert.1 this with rfl | h
      · exact absurd hx (notMem_erase _ _)
      · exact h
    · rw [card_erase_of_mem h1]
      have : 1 ≤ A.card := card_pos.2 ⟨i, h1⟩
      omega

theorem type_unique {T A : Finset (Fin n)} {i j : Fin n} (hi : i ∉ T) (hiA : i ∈ A)
    (hj : A ⊆ insert j T) : i = j := by
  rcases mem_insert.1 (hj hiA) with h | h
  · exact h
  · exact absurd h hi

theorem card_S {h : ℕ} (hh : 2 ≤ h) {T : Finset (Fin n)} (hT : T.card = h - 1) {i : Fin n}
    (hi : i ∉ T) : 2 ^ (h - 1) - h ≤ (S h T i).card := by
  rw [S, card_image_of_injOn]
  · have htot := card_filter_add_card_filter_not (s := T.powerset)
      (fun B : Finset (Fin n) => B.card + 1 ≤ h - 2)
    rw [card_powerset, hT] at htot
    have hneg : (T.powerset.filter (fun B : Finset (Fin n) => ¬ (B.card + 1 ≤ h - 2))).card ≤ h := by
      calc _ ≤ (T.powersetCard (h - 2) ∪ T.powersetCard (h - 1)).card := by
            apply card_le_card
            intro B hB
            rw [mem_filter, mem_powerset] at hB
            have := card_le_card hB.1
            rw [mem_union, mem_powersetCard, mem_powersetCard]
            by_cases e : B.card = h - 2
            · exact Or.inl ⟨hB.1, e⟩
            · exact Or.inr ⟨hB.1, by omega⟩
        _ ≤ (T.powersetCard (h - 2)).card + (T.powersetCard (h - 1)).card := card_union_le _ _
        _ = h := by
            rw [card_powersetCard, card_powersetCard, hT, Nat.choose_self]
            have e : h - 1 = (h - 2) + 1 := by omega
            rw [e, Nat.choose_succ_self_right]; omega
    omega
  · intro B1 hB1 B2 hB2 he
    simp only [coe_filter, mem_powerset, Set.mem_setOf_eq] at hB1 hB2
    have h1 : i ∉ B1 := fun h => hi (hB1.1 h)
    have h2 : i ∉ B2 := fun h => hi (hB2.1 h)
    rw [← erase_insert h1, ← erase_insert h2, he]

theorem allowed_of_mem_S {h : ℕ} {T : Finset (Fin n)} {R : Finset (Fin n × Fin q)} {i : Fin n}
    (hi : i ∉ T) {A : Finset (Fin n)} (hA : A ∈ S h T i) :
    allowed h T R A = univ.filter (fun c => (i, c) ∉ R) := by
  rw [mem_S hi] at hA
  ext c
  simp only [allowed, mem_filter, mem_univ, true_and]
  constructor
  · intro H hc
    exact H i hi hc hA.1 hA.2.1 hA.2.2
  · intro H j hj hjc hjA hAj _
    have := type_unique hi hA.1 hAj
    subst this
    exact H hjc

theorem allowed_of_not_mem {h : ℕ} {T : Finset (Fin n)} {R : Finset (Fin n × Fin q)}
    {A : Finset (Fin n)} (hA : A ∉ (univ \ T).biUnion (S h T)) : allowed h T R A = univ := by
  ext c
  simp only [allowed, mem_filter, mem_univ, true_and, iff_true]
  intro j hj _ hjA hAj hc
  apply hA
  exact mem_biUnion.2 ⟨j, mem_sdiff.2 ⟨mem_univ _, hj⟩, (mem_S hj).2 ⟨hjA, hAj, hc⟩⟩

theorem disj_S {h : ℕ} {T : Finset (Fin n)} :
    ((univ \ T : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (S h T) := by
  intro i hi j hj hij
  simp only [coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, true_and, mem_coe] at hi hj
  rw [Function.onFun, disjoint_left]
  intro A hAi hAj
  rw [mem_S hi] at hAi
  rw [mem_S hj] at hAj
  exact hij (type_unique hi hAi.1 hAj.2.1)

theorem sum_r {T : Finset (Fin n)} {R : Finset (Fin n × Fin q)} (hR : R ⊆ Req q T) :
    ∑ i ∈ univ \ T, ((univ : Finset (Fin q)).filter (fun c => (i, c) ∈ R)).card = R.card := by
  have : R = (Req q T).filter (· ∈ R) := by
    ext p; simp only [mem_filter]; exact ⟨fun h => ⟨hR h, h⟩, fun h => h.2⟩
  conv_rhs => rw [this, card_filter, Req, sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [card_filter]

theorem key_bound (h : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) {T : Finset (Fin n)} (hT : T.card = h - 1)
    {R : Finset (Fin n × Fin q)} (hR : R ⊆ Req q T) (hRc : R.card = h + 1) :
    (∏ A : Finset (Fin n), ((allowed h T R A).card : ℝ)) ≤
      (q : ℝ) ^ (2 ^ n) * Real.exp (-((h + 1 : ℕ) : ℝ) * ((2 ^ (h - 1) - h : ℕ) : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set L := 2 ^ (h - 1) - h
  set r : Fin n → ℕ := fun i => ((univ : Finset (Fin q)).filter (fun c => (i, c) ∈ R)).card
  have hr_le : ∀ i, r i ≤ q := fun i => by
    simp only [r]; exact (card_filter_le _ _).trans (by simp)
  have hcard_allowed : ∀ i, i ∉ T → ∀ A ∈ S h T i, (allowed h T R A).card = q - r i := by
    intro i hi A hA
    rw [allowed_of_mem_S hi hA]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (fun c => (i, c) ∈ R)
    simp only [card_univ, Fintype.card_fin] at this
    simp only [r]; omega
  have step1 : (∏ A : Finset (Fin n), ((allowed h T R A).card : ℝ)) =
      (q : ℝ) ^ (2 ^ n) * ∏ A : Finset (Fin n), (((allowed h T R A).card : ℝ) / q) := by
    rw [show (q : ℝ) ^ (2 ^ n) = ∏ _A : Finset (Fin n), (q : ℝ) by
      rw [prod_const, card_univ, Fintype.card_finset, Fintype.card_fin], ← prod_mul_distrib]
    refine prod_congr rfl (fun A _ => ?_)
    field_simp
  have step2 : ∏ A : Finset (Fin n), (((allowed h T R A).card : ℝ) / q) =
      ∏ i ∈ univ \ T, (((q - r i : ℕ) : ℝ) / q) ^ (S h T i).card := by
    rw [← prod_subset (subset_univ ((univ \ T).biUnion (S h T))) (fun A _ hA => by
      rw [allowed_of_not_mem hA, card_univ, Fintype.card_fin]; field_simp)]
    rw [prod_biUnion disj_S]
    refine prod_congr rfl (fun i hi => ?_)
    have hi' : i ∉ T := (mem_sdiff.1 hi).2
    rw [← prod_const]
    exact prod_congr rfl (fun A hA => by rw [hcard_allowed i hi' A hA])
  have step3 : ∏ i ∈ univ \ T, (((q - r i : ℕ) : ℝ) / q) ^ (S h T i).card ≤
      ∏ i ∈ univ \ T, Real.exp (-((r i : ℝ) * L / q)) := by
    apply prod_le_prod
    · intro i _; positivity
    · intro i hi
      have hi' : i ∉ T := (mem_sdiff.1 hi).2
      have hb0 : (0 : ℝ) ≤ ((q - r i : ℕ) : ℝ) / q := by positivity
      have hb1 : ((q - r i : ℕ) : ℝ) / q ≤ 1 := by
        rw [div_le_one hq0]; exact_mod_cast Nat.sub_le _ _
      have hbe : ((q - r i : ℕ) : ℝ) / q ≤ Real.exp (-((r i : ℝ) / q)) := by
        rw [Nat.cast_sub (hr_le i), sub_div, div_self hq0.ne']
        have := Real.add_one_le_exp (-((r i : ℝ) / q))
        linarith
      calc (((q - r i : ℕ) : ℝ) / q) ^ (S h T i).card ≤ (((q - r i : ℕ) : ℝ) / q) ^ L :=
            pow_le_pow_of_le_one hb0 hb1 (card_S hh hT hi')
        _ ≤ (Real.exp (-((r i : ℝ) / q))) ^ L := pow_le_pow_left₀ hb0 hbe L
        _ = Real.exp (-((r i : ℝ) * L / q)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have step4 : ∏ i ∈ univ \ T, Real.exp (-((r i : ℝ) * L / q)) =
      Real.exp (-((h + 1 : ℕ) : ℝ) * (L : ℝ) / q) := by
    rw [← Real.exp_sum]
    congr 1
    have hs : ∑ i ∈ univ \ T, (r i : ℝ) = ((h + 1 : ℕ) : ℝ) := by
      rw [← hRc, ← sum_r hR]; push_cast; rfl
    rw [show ∑ i ∈ univ \ T, -((r i : ℝ) * L / q) = -((∑ i ∈ univ \ T, (r i : ℝ)) * L / q) by
      rw [sum_mul, sum_div, ← sum_neg_distrib]]
    rw [hs]; ring
  rw [step1, step2]
  calc (q : ℝ) ^ (2 ^ n) * ∏ i ∈ univ \ T, (((q - r i : ℕ) : ℝ) / q) ^ (S h T i).card
      ≤ (q : ℝ) ^ (2 ^ n) * ∏ i ∈ univ \ T, Real.exp (-((r i : ℝ) * L / q)) :=
        mul_le_mul_of_nonneg_left step3 (by positivity)
    _ = _ := by rw [step4]

def E (h : ℕ) (T : Finset (Fin n)) (R : Finset (Fin n × Fin q)) : Finset (Finset (Fin n) → Fin q) :=
  univ.filter (fun χ => ∀ p ∈ R, Missing h χ (insert p.1 T) p.2)

theorem E_sub (h : ℕ) (T : Finset (Fin n)) (R : Finset (Fin n × Fin q)) :
    E h T R ⊆ Fintype.piFinset (allowed h T R) := by
  intro χ hχ
  rw [E, mem_filter] at hχ
  rw [Fintype.mem_piFinset]
  intro A
  simp only [allowed, mem_filter, mem_univ, true_and]
  intro i _ hic _ hAi hAc
  exact hχ.2 (i, χ A) hic A hAi hAc rfl

theorem card_Req (T : Finset (Fin n)) : (Req q T).card = (n - T.card) * q := by
  rw [Req, card_product, card_univ_diff, card_univ, Fintype.card_fin, Fintype.card_fin]

theorem exists_good (h : ℕ) (hh : 2 ≤ h) (hn : h ≤ n) (hq : 1 ≤ q)
    (H : (n.choose (h - 1) : ℝ) * (((n - h + 1) * q).choose (h + 1) : ℝ) *
      Real.exp (-((h + 1 : ℕ) : ℝ) * ((2 ^ (h - 1) - h : ℕ) : ℝ) / q) < 1) :
    ∃ χ : Finset (Fin n) → Fin q, ∀ T : Finset (Fin n), T.card = h - 1 →
      ((Req q T).filter (fun p => Missing h χ (insert p.1 T) p.2)).card ≤ h := by
  classical
  set B : ℝ := (q : ℝ) ^ (2 ^ n) * Real.exp (-((h + 1 : ℕ) : ℝ) * ((2 ^ (h - 1) - h : ℕ) : ℝ) / q)
  set Bad := (powersetCard (h - 1) (univ : Finset (Fin n))).biUnion
    (fun T => (powersetCard (h + 1) (Req q T)).biUnion (fun R => E h T R))
  have hE : ∀ T ∈ powersetCard (h - 1) (univ : Finset (Fin n)), ∀ R ∈ powersetCard (h + 1) (Req q T),
      ((E h T R).card : ℝ) ≤ B := by
    intro T hT R hR
    rw [mem_powersetCard] at hT hR
    calc ((E h T R).card : ℝ) ≤ ((Fintype.piFinset (allowed h T R)).card : ℝ) := by
          exact_mod_cast card_le_card (E_sub h T R)
      _ = ∏ A : Finset (Fin n), ((allowed h T R A).card : ℝ) := by
          rw [Fintype.card_piFinset]; push_cast; rfl
      _ ≤ B := key_bound h hh hq hT.2 hR.1 hR.2
  have hBad : (Bad.card : ℝ) < (q : ℝ) ^ (2 ^ n) := by
    calc (Bad.card : ℝ) ≤ ∑ T ∈ powersetCard (h - 1) (univ : Finset (Fin n)),
          ∑ R ∈ powersetCard (h + 1) (Req q T), ((E h T R).card : ℝ) := by
          have h1 := card_biUnion_le (s := powersetCard (h - 1) (univ : Finset (Fin n)))
            (t := fun T => (powersetCard (h + 1) (Req q T)).biUnion (fun R => E h T R))
          have h2 : ∀ T : Finset (Fin n), ((powersetCard (h + 1) (Req q T)).biUnion (fun R => E h T R)).card ≤
              ∑ R ∈ powersetCard (h + 1) (Req q T), (E h T R).card := fun T => card_biUnion_le
          have h3 := le_trans h1 (sum_le_sum (fun T _ => h2 T))
          exact_mod_cast h3
      _ ≤ ∑ T ∈ powersetCard (h - 1) (univ : Finset (Fin n)),
          ∑ R ∈ powersetCard (h + 1) (Req q T), B :=
          sum_le_sum (fun T hT => sum_le_sum (fun R hR => hE T hT R hR))
      _ = (n.choose (h - 1) : ℝ) * (((n - h + 1) * q).choose (h + 1) : ℝ) * B := by
          rw [sum_congr rfl (fun T hT => by
            rw [sum_const, card_powersetCard, card_Req, (mem_powersetCard.1 hT).2,
              show n - (h - 1) = n - h + 1 by omega])]
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ < (q : ℝ) ^ (2 ^ n) := by
          have hq0 : (0 : ℝ) < (q : ℝ) ^ (2 ^ n) := by positivity
          have : (n.choose (h - 1) : ℝ) * (((n - h + 1) * q).choose (h + 1) : ℝ) * B =
              ((n.choose (h - 1) : ℝ) * (((n - h + 1) * q).choose (h + 1) : ℝ) *
                Real.exp (-((h + 1 : ℕ) : ℝ) * ((2 ^ (h - 1) - h : ℕ) : ℝ) / q)) * (q : ℝ) ^ (2 ^ n) := by
            simp only [B]; ring
          rw [this]
          calc _ < 1 * (q : ℝ) ^ (2 ^ n) := mul_lt_mul_of_pos_right H hq0
            _ = _ := one_mul _
  have hlt : Bad.card < (univ : Finset (Finset (Fin n) → Fin q)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hBad
  obtain ⟨χ, -, hχ⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨χ, fun T hT => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq (show h + 1 ≤ _ from hc)
  apply hχ
  refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, mem_biUnion.2 ⟨R,
    mem_powersetCard.2 ⟨hRsub.trans (filter_subset _ _), hRc⟩, ?_⟩⟩
  rw [E, mem_filter]
  exact ⟨mem_univ _, fun p hp => (mem_filter.1 (hRsub hp)).2⟩

end EHSSol

open EHSSol Finset in
theorem solution (n h q : ℕ) (h₂ : 2 ≤ h) (hn : h ≤ n) (hq : 2 ≤ q)
    (H : (n.choose (h-1) : ℝ)*(((n-h+1)*q).choose (h+1) : ℝ)*
      Real.exp (-((h+1 : ℕ) : ℝ)*((2^(h-1)-h : ℕ) : ℝ)/q) < 1) :
    ∃ f : Finset (Fin n) → Fin q, Prove2MeErdosHajnalSetMappingUpperBound.Covers f h := by
  obtain ⟨χ, hχ⟩ := exists_good h h₂ hn (by omega) H
  set Rq := ((powersetCard h (univ : Finset (Fin n))) ×ˢ (univ : Finset (Fin q))).filter
    (fun p => Missing h χ p.1 p.2)
  let t : Rq → Finset (Finset (Fin n)) := fun p => powersetCard (h - 1) p.1.1
  have hall : ∀ s : Finset Rq, s.card ≤ (s.biUnion t).card := by
    intro s
    have hm : ∀ p ∈ s, h ≤ ((s.biUnion t).bipartiteAbove (fun p T => T ∈ t p) p).card := by
      intro p hp
      have e : (s.biUnion t).bipartiteAbove (fun p T => T ∈ t p) p = t p := by
        ext T
        simp only [bipartiteAbove, mem_filter, mem_biUnion]
        exact ⟨fun h => h.2, fun h => ⟨⟨p, hp, h⟩, h⟩⟩
      rw [e]
      have hp1 := (mem_filter.1 p.2).1
      rw [mem_product, mem_powersetCard] at hp1
      simp only [t, card_powersetCard, hp1.1.2]
      rw [Nat.choose_symm (by omega : 1 ≤ h), Nat.choose_one_right]
    have hn : ∀ T ∈ s.biUnion t, (s.bipartiteBelow (fun p T => T ∈ t p) T).card ≤ h := by
      intro T hT
      obtain ⟨p0, _, hT0⟩ := mem_biUnion.1 hT
      have hTc : T.card = h - 1 := (mem_powersetCard.1 hT0).2
      have hbound := hχ T hTc
      set M := (Req q T).filter (fun p => Missing h χ (insert p.1 T) p.2) with hM
      have hsub : (s.bipartiteBelow (fun p T => T ∈ t p) T).map (Function.Embedding.subtype _) ⊆
          M.image (fun p => (insert p.1 T, p.2)) := by
        intro x hx
        rw [mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [bipartiteBelow, mem_filter] at hp
        have hpT : T ⊆ p.1.1 ∧ T.card = h - 1 := mem_powersetCard.1 hp.2
        have hp' := mem_filter.1 p.2
        have hY : p.1.1.card = h := (mem_powersetCard.1 (mem_product.1 hp'.1).1).2
        have hlt : T.card < p.1.1.card := by omega
        obtain ⟨i, hiY, hiT⟩ := exists_mem_notMem_of_card_lt_card hlt
        have hYeq : insert i T = p.1.1 := eq_of_subset_of_card_le (insert_subset hiY hpT.1)
          (by rw [card_insert_of_notMem hiT]; omega)
        rw [mem_image]
        refine ⟨(i, p.1.2), ?_, ?_⟩
        · rw [hM, mem_filter]
          refine ⟨mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, hiT⟩, mem_univ _⟩, ?_⟩
          show Missing h χ (insert i T) p.1.2
          rw [hYeq]; exact hp'.2
        · show (insert i T, p.1.2) = (p.1.1, p.1.2)
          rw [hYeq]
      calc (s.bipartiteBelow (fun p T => T ∈ t p) T).card
          = ((s.bipartiteBelow (fun p T => T ∈ t p) T).map (Function.Embedding.subtype _)).card :=
            (card_map _).symm
        _ ≤ (M.image (fun p => (insert p.1 T, p.2))).card := card_le_card hsub
        _ ≤ M.card := card_image_le
        _ ≤ h := hbound
    have hmul := card_mul_le_card_mul (fun p T => T ∈ t p) hm hn
    have hh0 : 0 < h := by omega
    exact Nat.le_of_mul_le_mul_right hmul hh0
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let F : Finset (Fin n) → Fin q := fun A =>
    if A.card ≤ h - 2 then χ A
    else if hA : ∃ p : Rq, f p = A then (Classical.choose hA).1.2 else ⟨0, by omega⟩
  refine ⟨F, fun Y hY c => ?_⟩
  by_cases hm : Missing h χ Y c
  · have hmem : (Y, c) ∈ Rq := mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hY⟩,
      mem_univ _⟩, hm⟩
    set p : Rq := ⟨(Y, c), hmem⟩
    have hfp := mem_powersetCard.1 (hft p)
    refine ⟨f p, hfp.1, ?_⟩
    have hex : ∃ p' : Rq, f p' = f p := ⟨p, rfl⟩
    simp only [F, show ¬ ((f p).card ≤ h - 2) by rw [hfp.2]; omega, if_false, dif_pos hex]
    have := hfinj (Classical.choose_spec hex)
    rw [this]
  · simp only [Missing, not_forall, not_not] at hm
    obtain ⟨A, hAY, hAc, hχA⟩ := hm
    exact ⟨A, hAY, by simp only [F, if_pos hAc]; exact hχA⟩
