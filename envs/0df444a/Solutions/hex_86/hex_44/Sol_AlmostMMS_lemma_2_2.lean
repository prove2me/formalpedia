-- Prove2me | solution 1 for AlmostMMS.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:28:49.067089+00:00
-- url     : https://prove2.me/submissions/42783773-58ae-4b02-92d8-42a0d9c15fc5

import Mathlib
import Definitions.hex_5c.hex_08.Def_AlmostMMS_load
import Definitions.hex_a3.hex_5d.Def_AlmostMMS_SimulSatisfied

open Finset AlmostMMS

namespace AlmostMMSLemma22

theorem le_iff_lt_bp {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (hv : Antitone (v i))
    (α : ℝ) (e : Fin m) : α ≤ v i e ↔ e.val < bp v i α := by
  classical
  unfold bp
  constructor
  · intro h
    have hsub : (univ.filter fun e' : Fin m => e' ≤ e) ⊆ univ.filter fun e' => α ≤ v i e' := by
      intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he' ⊢
      exact h.trans (hv he')
    have hc : (univ.filter fun e' : Fin m => e' ≤ e).card = e.val + 1 := by
      have : (univ.filter fun e' : Fin m => e' ≤ e) = Iic e := by ext; simp
      rw [this, Fin.card_Iic]
    have := card_le_card hsub
    rw [hc] at this
    omega
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : (univ.filter fun e' => α ≤ v i e') ⊆ univ.filter fun e' : Fin m => e' < e := by
      intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he' ⊢
      by_contra hle
      push Not at hle
      exact absurd (he'.trans (hv hle)) (not_le.mpr hlt)
    have hc : (univ.filter fun e' : Fin m => e' < e).card = e.val := by
      have : (univ.filter fun e' : Fin m => e' < e) = Iio e := by ext; simp
      rw [this, Fin.card_Iio]
    have := card_le_card hsub
    omega

theorem bp_le {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (α : ℝ) : bp v i α ≤ m := by
  classical
  unfold bp
  exact (card_filter_le _ _).trans (by simp)

theorem card_filter_toType (π : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    ((univ : Finset π.ToType).filter fun x => p x.1).card = (π.filter p).card := by
  conv_rhs => rw [← Multiset.map_univ_coe π]
  rw [Multiset.filter_map, Multiset.card_map]
  rfl


theorem necessity {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i, Antitone (v i))
    (I : Finset (Fin n)) (π : Fin n → Multiset ℝ) (F : Finset (Fin m))
    (hS : SimulSatisfied v I π F) (ℓ : ℕ) :
    ∑ i ∈ I, load v i (π i) ℓ ≤ prefixCount F ℓ := by
  classical
  obtain ⟨B, hBF, hdisj, hsat⟩ := hS
  have key : ∀ i ∈ I, load v i (π i) ℓ ≤ ((B i).filter fun e => e.val < ℓ).card := by
    intro i hi
    obtain ⟨f, hf, hfB⟩ := hsat i hi
    rw [load, ← card_filter_toType]
    apply card_le_card_of_injOn f
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      have h1 := hfB x
      have h2 := (le_iff_lt_bp v i (hv i) _ _).1 h1.2
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨h1.1, by omega⟩
    · exact hf.injOn
  have hd : (I : Set (Fin n)).PairwiseDisjoint fun i => (B i).filter fun e => e.val < ℓ :=
    hdisj.mono fun i => filter_subset _ _
  calc ∑ i ∈ I, load v i (π i) ℓ ≤ ∑ i ∈ I, ((B i).filter fun e => e.val < ℓ).card :=
        sum_le_sum key
    _ = (I.biUnion fun i => (B i).filter fun e => e.val < ℓ).card := (card_biUnion hd).symm
    _ ≤ prefixCount F ℓ := by
        unfold prefixCount
        apply card_le_card
        intro e he
        simp only [mem_biUnion, mem_filter] at he ⊢
        obtain ⟨i, hi, heB, hel⟩ := he
        exact ⟨hBF i hi heB, hel⟩

theorem sufficiency {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i, Antitone (v i))
    (I : Finset (Fin n)) (π : Fin n → Multiset ℝ) (F : Finset (Fin m))
    (h : ∀ ℓ ≤ m, ∑ i ∈ I, load v i (π i) ℓ ≤ prefixCount F ℓ) :
    SimulSatisfied v I π F := by
  classical
  let ι := Σ i : I, (π i.1).ToType
  let t : ι → Finset (Fin m) := fun d => F.filter fun e => e.val < bp v d.1.1 d.2.1
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨d0, hd0, hmax⟩ := exists_mem_eq_sup s hs (fun d : ι => bp v d.1.1 d.2.1)
    set ℓ := s.sup (fun d : ι => bp v d.1.1 d.2.1) with hℓdef
    have hℓ : ℓ ≤ m := Finset.sup_le fun d _ => bp_le v _ _
    have h1 : prefixCount F ℓ ≤ (s.biUnion t).card := by
      unfold prefixCount
      apply card_le_card
      rw [hmax]
      exact subset_biUnion_of_mem t hd0
    have h2 : s.card ≤ ∑ i ∈ I, load v i (π i) ℓ := by
      have hsub : s ⊆ univ.filter (fun d : ι => bp v d.1.1 d.2.1 ≤ ℓ) := by
        intro d hd
        simp only [mem_filter, mem_univ, true_and]
        exact le_sup (f := fun d : ι => bp v d.1.1 d.2.1) hd
      refine (card_le_card hsub).trans (le_of_eq ?_)
      have hsig : univ.filter (fun d : ι => bp v d.1.1 d.2.1 ≤ ℓ) =
          (univ : Finset I).sigma fun a => univ.filter fun x : (π a.1).ToType =>
            bp v a.1 x.1 ≤ ℓ := by
        ext ⟨a, x⟩; rw [Finset.mem_sigma]; simp only [mem_filter, mem_univ, true_and]
      rw [hsig, card_sigma, ← Finset.sum_coe_sort I]
      refine sum_congr rfl fun a _ => ?_
      rw [load, ← card_filter_toType]
    exact h2.trans ((h ℓ hℓ).trans h1)
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun i => (univ.filter fun d : ι => d.1.1 = i).image f, ?_, ?_, ?_⟩
  · intro i _ e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨d, _, rfl⟩ := he
    exact (mem_filter.1 (hft d)).1
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro e he he'
    simp only [mem_image, mem_filter, mem_univ, true_and] at he he'
    obtain ⟨d, hd, rfl⟩ := he
    obtain ⟨d', hd', hdd⟩ := he'
    have := hf hdd
    subst this
    exact hij (hd.symm.trans hd')
  · intro i hi
    refine ⟨fun x => f ⟨⟨i, hi⟩, x⟩, ?_, ?_⟩
    · intro x y hxy
      exact eq_of_heq (Sigma.mk.inj (hf hxy)).2
    · intro x
      refine ⟨mem_image.2 ⟨_, by simp, rfl⟩, ?_⟩
      have := mem_filter.1 (hft ⟨⟨i, hi⟩, x⟩)
      exact (le_iff_lt_bp v i (hv i) _ _).2 this.2

theorem card_rank {m : ℕ} (A : Finset (Fin m)) (K : ℕ) :
    (A.filter fun e => (A.filter fun e' => e' ≤ e).card ≤ K).card = min A.card K := by
  classical
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hrs : ∀ e ∈ s, ((insert a s).filter fun e' => e' ≤ e) = s.filter fun e' => e' ≤ e := by
      intro e he
      rw [filter_insert, if_neg (not_le.mpr (hlt e he))]
    have hra : ((insert a s).filter fun e' => e' ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact le_rfl
      · exact (hlt e he).le
    have hfs : ((insert a s).filter fun e => ((insert a s).filter fun e' => e' ≤ e).card ≤ K) =
        if s.card + 1 ≤ K then insert a (s.filter fun e => (s.filter fun e' => e' ≤ e).card ≤ K)
        else s.filter fun e => (s.filter fun e' => e' ≤ e).card ≤ K := by
      ext e
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | he, hk⟩
        · rw [hra, card_insert_of_notMem ha] at hk
          simp [hk]
        · rw [hrs e he] at hk
          split_ifs <;> simp [he, hk]
      · intro hh
        split_ifs at hh with hK
        · rcases mem_insert.1 hh with rfl | hh
          · refine ⟨Or.inl rfl, ?_⟩
            rw [hra, card_insert_of_notMem ha]; exact hK
          · rw [mem_filter] at hh
            exact ⟨Or.inr hh.1, by rw [hrs e hh.1]; exact hh.2⟩
        · rw [mem_filter] at hh
          exact ⟨Or.inr hh.1, by rw [hrs e hh.1]; exact hh.2⟩
    rw [hfs, card_insert_of_notMem ha]
    split_ifs with hK
    · rw [card_insert_of_notMem (fun h => ha (mem_filter.1 h).1), ih]
      omega
    · rw [ih]; omega

theorem prefixCount_firstItems {m : ℕ} (F : Finset (Fin m)) (K ℓ : ℕ) :
    min (prefixCount F ℓ) K ≤ prefixCount (firstItems F K) ℓ := by
  classical
  unfold prefixCount
  set A := F.filter fun e => e.val < ℓ
  rw [← card_rank A K]
  apply card_le_card
  intro e he
  simp only [A, mem_filter] at he
  obtain ⟨⟨heF, hel⟩, hk⟩ := he
  have heq : (F.filter fun e' => e' ≤ e) = A.filter fun e' => e' ≤ e := by
    ext e'
    simp only [A, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_le_of_lt (Fin.le_def.1 h2) hel⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  simp only [firstItems, mem_filter]
  exact ⟨⟨heF, by rw [heq]; exact hk⟩, hel⟩

end AlmostMMSLemma22

open AlmostMMSLemma22 in
theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i, Antitone (v i))
    (I : Finset (Fin n)) (π : Fin n → Multiset ℝ) (F : Finset (Fin m)) :
    (SimulSatisfied v I π F ↔ ∀ ℓ ≤ m, ∑ i ∈ I, load v i (π i) ℓ ≤ prefixCount F ℓ) ∧
    ((∀ ℓ ≤ m, ∑ i ∈ I, load v i (π i) ℓ ≤ prefixCount F ℓ) →
      SimulSatisfied v I π (firstItems F (∑ i ∈ I, (π i).card))) ∧
    ((∀ ℓ ≤ m, ∑ i ∈ I, load v i (π i) ℓ ≤ ℓ) →
      SimulSatisfied v I π (univ.filter fun e => e.val < ∑ i ∈ I, (π i).card)) := by
  classical
  have hK : ∀ ℓ, ∑ i ∈ I, load v i (π i) ℓ ≤ ∑ i ∈ I, (π i).card := fun ℓ =>
    sum_le_sum fun i _ => Multiset.card_le_card (Multiset.filter_le _ _)
  have part2 : ∀ F : Finset (Fin m),
      (∀ ℓ ≤ m, ∑ i ∈ I, load v i (π i) ℓ ≤ prefixCount F ℓ) →
      SimulSatisfied v I π (firstItems F (∑ i ∈ I, (π i).card)) := by
    intro F h
    apply sufficiency v hv
    intro ℓ hℓ
    exact (le_min (h ℓ hℓ) (hK ℓ)).trans (prefixCount_firstItems F _ ℓ)
  refine ⟨⟨fun hS ℓ _ => necessity v hv I π F hS ℓ, sufficiency v hv I π F⟩, part2 F, ?_⟩
  intro h
  have hF : firstItems (univ : Finset (Fin m)) (∑ i ∈ I, (π i).card) =
      univ.filter fun e => e.val < ∑ i ∈ I, (π i).card := by
    ext e
    have : (univ.filter fun e' : Fin m => e' ≤ e) = Iic e := by ext; simp
    simp only [firstItems, mem_filter, mem_univ, true_and, this, Fin.card_Iic]
    omega
  rw [← hF]
  apply part2
  intro ℓ hℓ
  have : prefixCount (univ : Finset (Fin m)) ℓ = ℓ := by
    unfold prefixCount
    rw [Fin.card_filter_val_lt]
    omega
  rw [this]
  exact h ℓ hℓ
