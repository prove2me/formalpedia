-- Prove2me | solution 1 for BipMatchNC.Weighted.claim_3_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:09:55.738591+00:00
-- url     : https://prove2.me/submissions/8270515a-cd37-4089-8572-327da0328f85

import Mathlib
import Definitions.hex_45.hex_9c.Def_BipMatchNC_Weighted_Bipartite
import Definitions.hex_79.hex_78.Def_BipMatchNC_Weighted_Graph
import Definitions.hex_24.hex_05.Def_BipMatchNC_Weighted_BlowUp

set_option autoImplicit false

namespace BMW310
open BipMatchNC.Weighted

theorem trim {n : ℕ} : ∀ (s : ℕ) (v : Fin n → ℕ), ∑ j, v j = s → ∀ t ≤ s,
    ∃ v' : Fin n → ℕ, (∀ j, v' j ≤ v j) ∧ ∑ j, v' j = t := by
  intro s
  induction s with
  | zero =>
    intro v hv t ht
    exact ⟨v, fun _ => le_rfl, by omega⟩
  | succ s ih =>
    intro v hv t ht
    rcases Nat.lt_or_ge s t with h | h
    · exact ⟨v, fun _ => le_rfl, by omega⟩
    · obtain ⟨j, hj⟩ : ∃ j, 0 < v j := by
        by_contra hc
        push_neg at hc
        have : ∑ j, v j = 0 := Finset.sum_eq_zero (fun j _ => by have := hc j; omega)
        omega
      let v1 : Fin n → ℕ := fun b => v b - if b = j then 1 else 0
      have hv1 : ∑ b, v1 b + 1 = ∑ b, v b := by
        have : ∀ b, v1 b + (if b = j then 1 else 0) = v b := by
          intro b
          simp only [v1]
          split_ifs with hb
          · subst hb; omega
          · omega
        rw [← Finset.sum_congr rfl (fun b _ => this b), Finset.sum_add_distrib]
        simp
      obtain ⟨v', hv'le, hv'sum⟩ := ih v1 (by omega) t h
      refine ⟨v', fun b => (hv'le b).trans ?_, hv'sum⟩
      simp only [v1]
      omega

theorem complete {n : ℕ} (k : ℕ) : ∀ (d : ℕ) (Y : Fin n → Fin n → ℕ),
    n * k = ∑ i, ∑ j, Y i j + d → (∀ i, ∑ j, Y i j ≤ k) → (∀ j, ∑ i, Y i j ≤ k) →
    ∃ X : Fin n → Fin n → ℕ, (∀ i j, Y i j ≤ X i j) ∧ (∀ i, ∑ j, X i j = k) ∧
      (∀ j, ∑ i, X i j = k) := by
  intro d
  induction d with
  | zero =>
    intro Y htot hrow hcol
    refine ⟨Y, fun _ _ => le_rfl, ?_, ?_⟩
    · intro i
      by_contra hne
      have hlt : ∑ a, ∑ j, Y a j < ∑ _a : Fin n, k :=
        Finset.sum_lt_sum (fun a _ => hrow a) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hrow i) hne⟩
      simp at hlt
      omega
    · intro j
      by_contra hne
      have hlt : ∑ b, ∑ i, Y i b < ∑ _b : Fin n, k :=
        Finset.sum_lt_sum (fun b _ => hcol b) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hcol j) hne⟩
      rw [Finset.sum_comm] at hlt
      simp at hlt
      omega
  | succ d ih =>
    intro Y htot hrow hcol
    obtain ⟨i, hi⟩ : ∃ i, ∑ j, Y i j < k := by
      by_contra hc
      push_neg at hc
      have : ∑ _a : Fin n, k ≤ ∑ a, ∑ j, Y a j := Finset.sum_le_sum (fun a _ => hc a)
      simp at this
      omega
    obtain ⟨j, hj⟩ : ∃ j, ∑ a, Y a j < k := by
      by_contra hc
      push_neg at hc
      have : ∑ _b : Fin n, k ≤ ∑ b, ∑ a, Y a b := Finset.sum_le_sum (fun b _ => hc b)
      rw [Finset.sum_comm] at this
      simp at this
      omega
    let Y' : Fin n → Fin n → ℕ := fun a b => Y a b + if a = i ∧ b = j then 1 else 0
    have hrow' : ∀ a, ∑ b, Y' a b = ∑ b, Y a b + if a = i then 1 else 0 := by
      intro a
      simp only [Y', Finset.sum_add_distrib]
      congr 1
      by_cases ha : a = i
      · simp [ha]
      · simp [ha]
    have hcol' : ∀ b, ∑ a, Y' a b = ∑ a, Y a b + if b = j then 1 else 0 := by
      intro b
      simp only [Y', Finset.sum_add_distrib]
      congr 1
      by_cases hb : b = j
      · simp [hb]
      · simp [hb]
    have htot' : ∑ a, ∑ b, Y' a b = ∑ a, ∑ b, Y a b + 1 := by
      rw [Finset.sum_congr rfl (fun a _ => hrow' a), Finset.sum_add_distrib]
      simp
    obtain ⟨X, hXle, hXr, hXc⟩ := ih Y' (by omega)
      (fun a => by
        rw [hrow' a]
        split_ifs with ha
        · subst ha; omega
        · simpa using hrow a)
      (fun b => by
        rw [hcol' b]
        split_ifs with hb
        · subst hb; omega
        · simpa using hcol b)
    refine ⟨X, fun a b => le_trans ?_ (hXle a b), hXr, hXc⟩
    simp only [Y']
    omega

theorem birkhoff {n : ℕ} : ∀ (k : ℕ) (X : Fin n → Fin n → ℕ), (∀ i, ∑ j, X i j = k) →
    (∀ j, ∑ i, X i j = k) →
    ∃ σ : Fin k → Equiv.Perm (Fin n), ∀ i j,
      X i j = (Finset.univ.filter fun m => σ m i = j).card := by
  intro k
  induction k with
  | zero =>
    intro X hrow _
    refine ⟨fun m => m.elim0, fun i j => ?_⟩
    have := (Finset.sum_eq_zero_iff.1 (hrow i)) j (Finset.mem_univ _)
    simp [this]
  | succ k ih =>
    intro X hrow hcol
    classical
    have hall : ∀ S : Finset (Fin n),
        S.card ≤ (S.biUnion fun i => Finset.univ.filter fun j => 0 < X i j).card := by
      intro S
      set T := S.biUnion fun i => Finset.univ.filter fun j => 0 < X i j with hT
      have h1 : ∑ i ∈ S, ∑ j, X i j = S.card * (k + 1) := by
        rw [Finset.sum_congr rfl (fun i _ => hrow i)]
        simp
      have h2 : ∀ i ∈ S, ∑ j, X i j = ∑ j ∈ T, X i j := by
        intro i hi
        refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
        intro j _ hj
        by_contra hne
        apply hj
        rw [hT, Finset.mem_biUnion]
        exact ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
      have h3 : ∑ i ∈ S, ∑ j ∈ T, X i j ≤ ∑ j ∈ T, ∑ i, X i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      have h4 : ∑ j ∈ T, ∑ i, X i j = T.card * (k + 1) := by
        rw [Finset.sum_congr rfl (fun j _ => hcol j)]
        simp
      rw [Finset.sum_congr rfl h2] at h1
      have : S.card * (k + 1) ≤ T.card * (k + 1) := by omega
      exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos k)
    obtain ⟨g, hginj, hgm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    have hgpos : ∀ i, 0 < X i (g i) := fun i => (Finset.mem_filter.1 (hgm i)).2
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
    have hπ : ∀ i, π i = g i := fun i => rfl
    let X' : Fin n → Fin n → ℕ := fun i j => X i j - if π i = j then 1 else 0
    have hX' : ∀ i j, X' i j + (if π i = j then 1 else 0) = X i j := by
      intro i j
      simp only [X']
      split_ifs with h
      · have := hgpos i; rw [← hπ, h] at this; omega
      · omega
    obtain ⟨σ', hσ'⟩ := ih X'
      (fun i => by
        have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hX' i j)
        rw [Finset.sum_add_distrib, hrow i, Finset.sum_ite_eq] at this
        simp at this
        omega)
      (fun j => by
        have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hX' i j)
        rw [Finset.sum_add_distrib, hcol j] at this
        have e : ∑ i, (if π i = j then 1 else 0) = 1 := by
          simp_rw [Equiv.apply_eq_iff_eq_symm_apply]
          simp
        omega)
    refine ⟨Fin.cons π σ', fun i j => ?_⟩
    rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← Finset.card_filter, ← hσ' i j]
    have := hX' i j
    omega

theorem perm_sum {n k : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) (X : Fin n → Fin n → ℕ)
    (hX : ∀ i j, X i j = (Finset.univ.filter fun m => σ m i = j).card)
    (g : Fin n → Fin n → ℕ) :
    ∑ i, ∑ j, X i j * g i j = ∑ m, ∑ i, g i (σ m i) := by
  calc ∑ i, ∑ j, X i j * g i j
      = ∑ i, ∑ j, ∑ m, (if σ m i = j then g i j else 0) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hX, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        split_ifs <;> simp
    _ = ∑ i, ∑ m, ∑ j, (if σ m i = j then g i j else 0) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ m, g i (σ m i) := by simp [Finset.sum_ite_eq]
    _ = ∑ m, ∑ i, g i (σ m i) := Finset.sum_comm

theorem col_lt (n : ℕ) (i : Fin n) (t : Fin (n - 1)) : n + (i : ℕ) * (n - 1) + t < n * n := by
  have hi : (i : ℕ) + 1 ≤ n := i.2
  have h1 : ((i : ℕ) + 1) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
  have h2 : n + n * (n - 1) = n * n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : n * n = n * (n - 1) + n * 1 := by rw [← mul_add]; congr 1; omega
      omega
  have ht := t.2
  have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
  omega

def col (n : ℕ) (i : Fin n) (t : Fin (n - 1)) : Fin (n * n) :=
  ⟨n + (i : ℕ) * (n - 1) + t, col_lt n i t⟩

theorem col_inj (n : ℕ) (i : Fin n) : Function.Injective (fun t : Fin (n - 1) => col n i t) := by
  intro t t' h
  have hv : n + (i : ℕ) * (n - 1) + t = n + (i : ℕ) * (n - 1) + t' := congrArg Fin.val h
  exact Fin.ext (by omega)

def emb (n : ℕ) (j : Fin n) : Fin (n * n) := ⟨j, lt_of_lt_of_le j.2 (Nat.le_mul_self n)⟩

theorem extAdj_emb {n : ℕ} (G : BipGraph n) (i j : Fin n) : extAdj G i (emb n j) = G.adj i j := by
  unfold extAdj emb
  simp [j.2]

def w0 {n : ℕ} (G : BipGraph n) (w : Fin n → Fin n → ℕ) (i j : Fin n) : ℕ :=
  if G.adj i j = true then w i j else 0

theorem pm_le {n : ℕ} (E : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, E i (σ i) = true) :
    matchingWeight w σ ≤ maxPerfectMatchingWeight E w := by
  unfold maxPerfectMatchingWeight
  apply Finset.le_sup (f := fun e : Fin n ≃ Fin n => matchingWeight w e) (b := (σ : Fin n ≃ Fin n))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

theorem main {n r D : ℕ} (G : BipGraph n) (w : Fin n → Fin n → ℕ)
    (f : Fin n × Fin D → Fin (n * n) × Fin r)
    (hf : IsLeftSaturatingOn (blowUpAdj G r D) f) (e : ℕ)
    (hW : G.maxEdgeWeight w ≠ 0 → n * r ≤ D + e) :
    matchingWeight (blowUpWeight w r D) f ≤
      r * G.maxPMWeight w + 2 * n * (n * e) * G.maxEdgeWeight w := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [matchingWeight]
  set W := G.maxEdgeWeight w with hWdef
  set ws := G.maxPMWeight w with hwsdef
  have hadjf : ∀ a, extAdj G a.1 (f a).1 = true := hf.2
  have hwW : ∀ i j, G.adj i j = true → w i j ≤ W := by
    intro i j h
    rw [hWdef, BipGraph.maxEdgeWeight]
    exact Finset.le_sup (f := fun e : Fin n × Fin n => w e.1 e.2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩)
  have hw0W : ∀ i j, w0 G w i j ≤ W := by
    intro i j; unfold w0; split_ifs with h
    · exact hwW i j h
    · exact Nat.zero_le _
  have hPMw : ∀ σ : Equiv.Perm (Fin n), (∀ i, G.adj i (σ i) = true) →
      ∑ i, w i (σ i) ≤ ws := by
    intro σ hσ
    rw [hwsdef, BipGraph.maxPMWeight]
    exact pm_le G.adj w σ hσ
  let x : Fin n → Fin n → ℕ := fun i j =>
    (Finset.univ.filter fun a : Fin n × Fin D => a.1 = i ∧ ((f a).1 : ℕ) = j).card
  have hweight : matchingWeight (blowUpWeight w r D) f = ∑ i, ∑ j, x i j * w0 G w i j := by
    have hper : ∀ a : Fin n × Fin D, blowUpWeight w r D a (f a) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if a.1 = i ∧ ((f a).1 : ℕ) = (j : ℕ) then w0 G w i j else 0) := by
      intro a
      by_cases h : ((f a).1 : ℕ) < n
      · have hadj : G.adj a.1 ⟨(f a).1, h⟩ = true := by
          have := hadjf a
          have he : (f a).1 = emb n ⟨(f a).1, h⟩ := Fin.ext rfl
          rw [he, extAdj_emb] at this
          exact this
        rw [Finset.sum_eq_single a.1, Finset.sum_eq_single (⟨(f a).1, h⟩ : Fin n)]
        · simp [blowUpWeight, h, w0, hadj]
        · intro b _ hb
          rw [if_neg]
          rintro ⟨_, hb'⟩
          exact hb (Fin.ext hb'.symm)
        · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro b _ hb
          apply Finset.sum_eq_zero
          intro j _
          rw [if_neg]
          rintro ⟨hb', _⟩
          exact hb hb'.symm
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · have : blowUpWeight w r D a (f a) = 0 := by simp [blowUpWeight, h]
        rw [this]
        symm
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg]
        rintro ⟨_, hj⟩
        have := j.2
        omega
    unfold matchingWeight
    rw [Finset.sum_congr rfl (fun a _ => hper a), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hxadj : ∀ i j, ¬ G.adj i j = true → x i j = 0 := by
    intro i j hij
    simp only [x]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a _ ⟨rfl, hj⟩
    apply hij
    have := hadjf a
    have he : (f a).1 = emb n j := Fin.ext hj
    rw [he, extAdj_emb] at this
    exact this
  have hcol : ∀ j, ∑ i, x i j ≤ r := by
    intro j
    have h1 : ∑ i, x i j =
        (Finset.univ.filter fun a : Fin n × Fin D => ((f a).1 : ℕ) = j).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin n × Fin D => a.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [x, Finset.filter_filter]
      congr 1
      ext a; simp [and_comm]
    rw [h1]
    have h2 : (({emb n j} : Finset (Fin (n * n))) ×ˢ (Finset.univ : Finset (Fin r))).card = r := by
      rw [Finset.card_product]; simp
    refine le_trans (Finset.card_le_card_of_injOn f ?_ hf.1.injOn) h2.le
    intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton]
    exact ⟨Fin.ext ha, Finset.mem_univ _⟩
  have hrow : ∀ i, D ≤ ∑ j, x i j + (n - 1) * r := by
    intro i
    have hA : (Finset.univ.filter fun a : Fin n × Fin D => a.1 = i).card = D := by
      have : (Finset.univ.filter fun a : Fin n × Fin D => a.1 = i) = {i} ×ˢ Finset.univ := by
        ext a
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        simp
      rw [this, Finset.card_product]; simp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun a : Fin n × Fin D => a.1 = i) (fun a => ((f a).1 : ℕ) < n)
    have hR : ((Finset.univ.filter fun a : Fin n × Fin D => a.1 = i).filter
        fun a => ((f a).1 : ℕ) < n).card = ∑ j, x i j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin n × Fin D => ((f a).1 : ℕ))
        (t := Finset.range n)
        (by intro a ha; simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio] at ha ⊢; exact ha.2)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [x, Finset.filter_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact j.2⟩, h3⟩
    have hP : ((Finset.univ.filter fun a : Fin n × Fin D => a.1 = i).filter
        fun a => ¬ ((f a).1 : ℕ) < n).card ≤ (n - 1) * r := by
      have hT : ((Finset.univ.image fun t : Fin (n - 1) => col n i t) ×ˢ
          (Finset.univ : Finset (Fin r))).card = (n - 1) * r := by
        rw [Finset.card_product, Finset.card_image_of_injective _ (col_inj n i)]; simp
      rw [← hT]
      apply Finset.card_le_card_of_injOn f
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at ha
        obtain ⟨rfl, hlt⟩ := ha
        have hij := hadjf a
        unfold extAdj at hij
        rw [dif_neg hlt, decide_eq_true_iff] at hij
        have h3 : ((a.1 : ℕ) + 1) * (n - 1) = (a.1 : ℕ) * (n - 1) + (n - 1) := by ring
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_image]
        refine ⟨⟨⟨((f a).1 : ℕ) - n - (a.1 : ℕ) * (n - 1), by omega⟩, Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩
        apply Fin.ext
        show n + (a.1 : ℕ) * (n - 1) + (((f a).1 : ℕ) - n - (a.1 : ℕ) * (n - 1)) = (f a).1
        omega
      · exact hf.1.injOn
    omega
  have htrim : ∀ i, ∃ v' : Fin n → ℕ, (∀ j, v' j ≤ x i j) ∧ ∑ j, v' j = min (∑ j, x i j) r :=
    fun i => trim (∑ j, x i j) (x i) rfl _ (min_le_left _ _)
  choose x' hx'le hx'sum using htrim
  have hx'adj : ∀ i j, ¬ G.adj i j = true → x' i j = 0 := fun i j h => by
    have := hx'le i j; rw [hxadj i j h] at this; omega
  have hx'row : ∀ i, ∑ j, x' i j ≤ r := fun i => by rw [hx'sum]; exact min_le_right _ _
  have hx'col : ∀ j, ∑ i, x' i j ≤ r := fun j =>
    le_trans (Finset.sum_le_sum (fun i _ => hx'le i j)) (hcol j)
  have hx'tot : ∑ i, ∑ j, x' i j ≤ n * r := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hx'row i); simpa using this
  obtain ⟨X, hXle, hXr, hXc⟩ :=
    complete r (n * r - ∑ i, ∑ j, x' i j) x' (by omega) hx'row hx'col
  obtain ⟨σ, hσ⟩ := birkhoff r X hXr hXc
  set L := ∑ i, ∑ j, (x i j - x' i j) with hL
  set Z := ∑ i, ∑ j, (X i j - x' i j) with hZ
  set NE := ∑ i, ∑ j, X i j * (if G.adj i j = true then 0 else 1) with hNE
  have c1 : ∑ i, ∑ j, x i j * w0 G w i j ≤ ∑ i, ∑ j, x' i j * w0 G w i j + W * L := by
    rw [hL, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have h1 := hx'le i j
    have h2 := hw0W i j
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, Nat.add_sub_cancel_left, add_mul]
    have : d * w0 G w i j ≤ W * d := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h2
    omega
  have c2 : ∑ i, ∑ j, x' i j * w0 G w i j ≤ ∑ i, ∑ j, X i j * w0 G w i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Nat.mul_le_mul_right _ (hXle i j)))
  have c3 : ∑ i, ∑ j, X i j * w0 G w i j ≤ r * ws + n * W * NE := by
    have p1 := perm_sum σ X hσ (w0 G w)
    have p2 := perm_sum σ X hσ (fun i j => if G.adj i j = true then 0 else 1)
    beta_reduce at p2
    rw [p1, hNE, p2]
    have key : ∀ m, ∑ i, w0 G w i (σ m i) ≤
        ws + n * W * ∑ i, (if G.adj i (σ m i) = true then 0 else 1) := by
      intro m
      by_cases hall : ∀ i, G.adj i (σ m i) = true
      · have : ∑ i, w0 G w i (σ m i) = ∑ i, w i (σ m i) :=
          Finset.sum_congr rfl (fun i _ => by simp [w0, hall i])
        rw [this]
        exact le_trans (hPMw (σ m) hall) (Nat.le_add_right _ _)
      · push_neg at hall
        obtain ⟨i0, hi0⟩ := hall
        have h1 : 1 ≤ ∑ i, (if G.adj i (σ m i) = true then 0 else 1) := by
          have := Finset.single_le_sum (f := fun i => if G.adj i (σ m i) = true then 0 else 1)
            (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
          simpa [hi0] using this
        have h2 : ∑ i, w0 G w i (σ m i) ≤ n * W := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hw0W i (σ m i))
          simpa using this
        have h3 : n * W ≤ n * W * ∑ i, (if G.adj i (σ m i) = true then 0 else 1) :=
          Nat.le_mul_of_pos_right _ h1
        omega
    calc ∑ m, ∑ i, w0 G w i (σ m i)
        ≤ ∑ m, (ws + n * W * ∑ i, (if G.adj i (σ m i) = true then 0 else 1)) :=
          Finset.sum_le_sum (fun m _ => key m)
      _ = r * ws + n * W * ∑ m, ∑ i, (if G.adj i (σ m i) = true then 0 else 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have c4 : NE ≤ Z := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    by_cases h : G.adj i j = true
    · simp [h]
    · rw [if_neg h, hx'adj i j h]; omega
  have hZ' : Z + ∑ i, ∑ j, x' i j = n * r := by
    rw [hZ, ← Finset.sum_add_distrib]
    have : ∀ i, ∑ j, (X i j - x' i j) + ∑ j, x' i j = r := by
      intro i
      rw [← Finset.sum_add_distrib, ← hXr i]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hXle i j))
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  have hx'min : ∑ i, ∑ j, x' i j = ∑ i, min (∑ j, x i j) r :=
    Finset.sum_congr rfl (fun i _ => hx'sum i)
  have hL' : L + ∑ i, min (∑ j, x i j) r = ∑ i, ∑ j, x i j := by
    rw [hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hx'sum i, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hx'le i j))
  have hsumrho : ∑ i, ∑ j, x i j ≤ n * r := by
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcol j)
    simpa using this
  rw [hweight]
  by_cases hW0 : W = 0
  · have e1 : W * L = 0 := by rw [hW0, zero_mul]
    have e2 : n * W * NE = 0 := by rw [hW0]; ring
    omega
  · have hnr := hW hW0
    have hnr1 : (n - 1) * r + r = n * r := by
      rw [← Nat.succ_mul]; congr 1; omega
    have hmin : ∀ i, r ≤ min (∑ j, x i j) r + e := by
      intro i
      have := hrow i
      omega
    have hmin' : n * r ≤ ∑ i, min (∑ j, x i j) r + n * e := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmin i)
      rw [Finset.sum_add_distrib] at this
      simpa using this
    have hLb : L ≤ n * e := by omega
    have hNEb : NE ≤ n * e := by omega
    have k1 : n * W * NE ≤ n * (n * e) * W := by
      calc n * W * NE ≤ n * W * (n * e) := Nat.mul_le_mul_left _ hNEb
        _ = n * (n * e) * W := by ring
    have k2 : W * L ≤ n * (n * e) * W := by
      calc W * L ≤ W * (n * e) := Nat.mul_le_mul_left _ hLb
        _ ≤ W * (n * e) * n := Nat.le_mul_of_pos_right _ hn
        _ = n * (n * e) * W := by ring
    have k3 : 2 * n * (n * e) * W = n * (n * e) * W + n * (n * e) * W := by ring
    omega

theorem claim (n r δ : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ)
    (hδ : n ≤ δ) (hr : 4 * n ^ 3 * δ * G.maxEdgeWeight w < r)
    (f : Fin n × Fin (n * (r - δ)) → Fin (n * n) × Fin r)
    (hf : IsLeftSaturatingOn (blowUpAdj G r (n * (r - δ))) f) :
    matchingWeight (blowUpWeight w r (n * (r - δ))) f ≤
      r * G.maxPMWeight w + 2 * n ^ 3 * δ * G.maxEdgeWeight w := by
  have hcond : G.maxEdgeWeight w ≠ 0 → n * r ≤ n * (r - δ) + n * δ := by
    intro hW
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp
    have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have h2 : 1 ≤ 4 * n ^ 3 * G.maxEdgeWeight w := by
      have := Nat.pos_of_ne_zero hW
      nlinarith
    have h3 : δ ≤ 4 * n ^ 3 * δ * G.maxEdgeWeight w := by
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * (4 * n ^ 3 * G.maxEdgeWeight w) := Nat.mul_le_mul_left _ h2
        _ = 4 * n ^ 3 * δ * G.maxEdgeWeight w := by ring
    rw [← mul_add, Nat.sub_add_cancel (by omega : δ ≤ r)]
  have h := main G w f hf (n * δ) hcond
  calc matchingWeight (blowUpWeight w r (n * (r - δ))) f
      ≤ r * G.maxPMWeight w + 2 * n * (n * (n * δ)) * G.maxEdgeWeight w := h
    _ = r * G.maxPMWeight w + 2 * n ^ 3 * δ * G.maxEdgeWeight w := by ring

end BMW310

open BipMatchNC.Weighted in
theorem solution (n r δ : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ) (hPM : G.HasPM)
    (hδ : n ≤ δ) (hr : 4 * n ^ 3 * δ * G.maxEdgeWeight w < r)
    (f : Fin n × Fin (n * (r - δ)) → Fin (n * n) × Fin r)
    (hf : IsLeftSaturatingOn (blowUpAdj G r (n * (r - δ))) f) :
    matchingWeight (blowUpWeight w r (n * (r - δ))) f ≤
      r * G.maxPMWeight w + 2 * n ^ 3 * δ * G.maxEdgeWeight w :=
  BMW310.claim n r δ G w hδ hr f hf

#print axioms solution
