-- Prove2me | solution 1 for CardinCollinsNagatsu2026.diagMoment_eq_H
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:41:05.55335+00:00
-- url     : https://prove2.me/submissions/872dc9eb-d807-48fe-a632-9fcfdee23f34

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Base

open CardinCollinsNagatsu2026 Finset

variable {N : ℕ}

lemma monomial_eq_ite (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    monomial E g = if (∀ e ∈ E, g e.1 = e.2) then 1 else 0 := by
  unfold monomial entry
  rw [Finset.prod_ite_zero]
  simp

/-- The number of permutations fixing a set `I` pointwise. -/
lemma card_fix (I : Finset (Fin N)) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ i ∈ I, g i = i)).card =
      (N - I.card).factorial := by
  classical
  have h1 : Fintype.card {x : Fin N // x ∉ I} = N - I.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ I)]
    simp
  rw [← Fintype.card_subtype]
  have e1 : {g : Equiv.Perm (Fin N) // ∀ i ∈ I, g i = i} ≃
      {f : Equiv.Perm (Fin N) // ∀ a, ¬ (a ∉ I) → f a = a} :=
    Equiv.subtypeEquivRight (fun g => by simp)
  rw [Fintype.card_congr e1,
    Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin N => x ∉ I)).symm,
    Fintype.card_perm, h1]

lemma exists_perm_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    ∃ g : Equiv.Perm (Fin N), ∀ e ∈ E, g e.1 = e.2 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a E ha ih =>
    have hE' : IsMatching E := fun e he e' he' h =>
      hE e (mem_insert_of_mem he) e' (mem_insert_of_mem he') h
    obtain ⟨g, hg⟩ := ih hE'
    refine ⟨Equiv.swap (g a.1) a.2 * g, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    · have hne : e ≠ a := fun h => ha (h ▸ he)
      have h1 : e.1 ≠ a.1 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inl h))
      have h2 : e.2 ≠ a.2 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inr h))
      rw [Equiv.Perm.mul_apply, hg e he]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hg e he]; exact fun h => h1 (g.injective h)
      · exact h2

lemma card_image_fst (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (E.image Prod.fst).card = E.card :=
  Finset.card_image_of_injOn (fun e he e' he' h => hE e he e' he' (Or.inl h))

lemma card_le_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) : E.card ≤ N := by
  rw [← card_image_fst E hE]
  exact (Finset.card_le_univ _).trans (by simp)

lemma card_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card =
      (N - E.card).factorial := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_perm_of_matching E hE
  rw [← card_image_fst E hE, ← card_fix (E.image Prod.fst)]
  apply Finset.card_bij (fun g _ => g₀⁻¹ * g)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    rw [Equiv.Perm.mul_apply, hg e he, ← hg₀ e he]
    simp
  · intro g _ g' _ h
    exact mul_left_cancel h
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    refine ⟨g₀ * h, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    intro e he
    rw [Equiv.Perm.mul_apply, hh e.1 (Finset.mem_image_of_mem _ he), hg₀ e he]

lemma filter_not_matching (E : Finset (Fin N × Fin N)) (hE : ¬ IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro g _ hg
  apply hE
  intro e he e' he' h
  have h1 : e.1 = e'.1 := by
    rcases h with h | h
    · exact h
    · apply g.injective; rw [hg e he, hg e' he', h]
  have h2 : e.2 = e'.2 := by rw [← hg e he, ← hg e' he', h1]
  exact Prod.ext h1 h2

theorem permExp_monomial' (E : Finset (Fin N × Fin N)) :
    permExp N (monomial E) = matchProb N E := by
  classical
  unfold permExp matchProb
  have hsum : ∑ g : Equiv.Perm (Fin N), monomial E g =
      ((univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card : ℝ) := by
    simp only [monomial_eq_ite]
    rw [Finset.sum_boole]
  rw [hsum]
  by_cases hE : IsMatching E
  · rw [if_pos hE, card_matching E hE]
    have hle : E.card ≤ N := card_le_of_matching E hE
    have hfac := Nat.factorial_mul_descFactorial hle
    rw [← hfac]
    push_cast
    have h1 : ((N - E.card).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (N.descFactorial E.card : ℝ) ≠ 0 := by
      have : N.descFactorial E.card ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    field_simp
  · rw [if_neg hE, filter_not_matching E hE]
    simp

end CardinCollinsNagatsu2026.Base

namespace CardinCollinsNagatsu2026.Lin

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base Finset

variable {N : ℕ}

lemma permExp_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, permExp N (f i) := by
  unfold permExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma permExp_mul_const (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ) :
    permExp N (fun g => f g * c) = permExp N f * c := by
  unfold permExp
  rw [← Finset.sum_mul]
  ring

lemma permExp_add (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g + h g) = permExp N f + permExp N h := by
  unfold permExp
  rw [Finset.sum_add_distrib, add_div]

lemma permExp_sub (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g - h g) = permExp N f - permExp N h := by
  unfold permExp
  rw [Finset.sum_sub_distrib, sub_div]

lemma permExp_const (c : ℝ) : permExp N (fun _ => c) = c := by
  unfold permExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma isMatching_singleton (e : Fin N × Fin N) : IsMatching ({e} : Finset (Fin N × Fin N)) := by
  intro a ha b hb _
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]

lemma isMatching_subset {A B : Finset (Fin N × Fin N)} (h : A ⊆ B) (hB : IsMatching B) :
    IsMatching A := fun e he e' he' hh => hB e (h he) e' (h he') hh

lemma matchProb_of_matching {E : Finset (Fin N × Fin N)} (hE : IsMatching E) :
    matchProb N E = 1 / (N.descFactorial E.card : ℝ) := by
  unfold matchProb
  rw [if_pos hE]

lemma matchProb_of_not_matching {E : Finset (Fin N × Fin N)} (hE : ¬ IsMatching E) :
    matchProb N E = 0 := by
  unfold matchProb
  rw [if_neg hE]

lemma permExp_entry (e : Fin N × Fin N) : permExp N (entry e) = 1 / (N : ℝ) := by
  have h : entry e = monomial {e} := by
    funext g
    simp [monomial]
  rw [h, permExp_monomial', matchProb_of_matching (isMatching_singleton e)]
  simp

lemma prod_monomial {ι : Type*} (A : Finset ι) (E : ι → Finset (Fin N × Fin N))
    (g : Equiv.Perm (Fin N)) : ∏ t ∈ A, monomial (E t) g = monomial (A.biUnion E) g := by
  classical
  simp only [monomial_eq_ite]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  by_cases h : ∀ t ∈ A, ∀ e ∈ E t, g e.1 = e.2
  · rw [if_pos h, if_pos]
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    exact h t ht e he
  · rw [if_neg h, if_neg]
    intro h'
    exact h (fun t ht e he => h' e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩))

lemma monomial_eq_prod (A : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    ∏ e ∈ A, entry e g = monomial A g := rfl

/-- Expansion of a product of centered entries. -/
lemma permExp_prod_centered (S : Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card := by
  have h1 : ∀ g, ∏ e ∈ S, centered N (entry e) g =
      ∑ A ∈ S.powerset, monomial A g * (-1 / (N : ℝ)) ^ (S \ A).card := by
    intro g
    simp only [centered, permExp_entry, sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const, monomial_eq_prod]
    congr 2
    ring
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']

end CardinCollinsNagatsu2026.Lin

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

theorem power_reduction' {N : ℕ} (_hN : 1 ≤ N) (e : Fin N × Fin N) (ℓ : ℕ)
    (g : Equiv.Perm (Fin N)) :
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * centered N (entry e) g + betaCoef N ℓ ∧
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * entry e g + (-1 / (N : ℝ)) ^ ℓ := by
  unfold centered
  rw [permExp_entry]
  unfold entry alphaCoef betaCoef
  split_ifs
  · constructor <;> ring
  · constructor
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring

theorem two_blocks' {N : ℕ} (E1 E2 : Finset (Fin N × Fin N)) :
    permExp N (fun g => centered N (monomial E1) g * centered N (monomial E2) g) =
      matchProb N (E1 ∪ E2) - matchProb N E1 * matchProb N E2 := by
  classical
  have hmul : ∀ g, monomial E1 g * monomial E2 g = monomial (E1 ∪ E2) g := by
    intro g
    have := prod_monomial (N := N) ({true, false} : Finset Bool)
      (fun b => if b then E1 else E2) g
    rw [Finset.prod_pair (by decide)] at this
    simp only [if_true, Bool.false_eq_true, if_false] at this
    rw [this]
    congr 1
    ext e
    simp
  have h1 : ∀ g, centered N (monomial E1) g * centered N (monomial E2) g =
      monomial (E1 ∪ E2) g - monomial E1 g * matchProb N E2 - monomial E2 g * matchProb N E1 +
        matchProb N E1 * matchProb N E2 := by
    intro g
    simp only [centered, permExp_monomial']
    rw [← hmul]
    ring
  simp only [h1]
  rw [permExp_add, permExp_sub, permExp_sub, permExp_mul_const, permExp_mul_const, permExp_const,
    permExp_monomial', permExp_monomial', permExp_monomial']
  ring

theorem prop_2_1' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      ∑ A ∈ (univ : Finset (Fin T)).powerset,
        (-1 : ℝ) ^ (T - A.card) * matchProb N (A.biUnion E) *
          ∏ t ∈ univ \ A, matchProb N (E t) := by
  classical
  have h1 : ∀ g, ∏ t, centered N (monomial (E t)) g =
      ∑ A ∈ (univ : Finset (Fin T)).powerset, monomial (A.biUnion E) g *
        ((-1 : ℝ) ^ (T - A.card) * ∏ t ∈ univ \ A, matchProb N (E t)) := by
    intro g
    simp only [centered, permExp_monomial', sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [prod_monomial, Finset.prod_neg, Finset.card_univ_diff, Fintype.card_fin]
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']
  ring

theorem disjoint_blocks_eq_H' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N))
    (hm : ∀ t, IsMatching (E t))
    (hd : ∀ t t', t ≠ t' → ∀ e ∈ E t, ∀ e' ∈ E t', e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      Hfun N 0 (fun t => (E t).card) := by
  classical
  rw [prop_2_1']
  unfold Hfun
  refine Finset.sum_congr rfl fun A _ => ?_
  have hU : IsMatching (A.biUnion E) := by
    intro e he e' he' h
    obtain ⟨t, -, het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t', -, het'⟩ := Finset.mem_biUnion.mp he'
    by_cases htt : t = t'
    · subst htt; exact hm t e het e' het' h
    · have := hd t t' htt e het e' het'
      rcases h with h | h
      · exact absurd h this.1
      · exact absurd h this.2
  have hcard : (A.biUnion E).card = ∑ t ∈ A, (E t).card := by
    apply Finset.card_biUnion
    intro t _ t' _ htt
    show Disjoint (E t) (E t')
    rw [Finset.disjoint_left]
    intro e he he'
    exact (hd t t' htt e he e he').1 rfl
  rw [matchProb_of_matching hU, hcard, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [matchProb_of_matching (hm t)]

theorem matching_singletons' {N : ℕ} (S : Finset (Fin N × Fin N)) (hS : IsMatching S) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) *
        (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ) := by
  classical
  rw [permExp_prod_centered]
  have h1 : ∀ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card =
      (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ)) A.card := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [matchProb_of_matching (isMatching_subset hAS hS), Finset.card_sdiff_of_subset hAS]
    ring
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_powerset_apply_card
    (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

lemma card_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun i : Fin N => (i : ℕ) < k)).card = k := by
  have : (univ.filter (fun i : Fin N => (i : ℕ) < k)) =
      (univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [this, card_map, card_univ, Fintype.card_fin]

def diagSet (N k : ℕ) : Finset (Fin N × Fin N) :=
  (univ.filter (fun i : Fin N => (i : ℕ) < k)).image (fun i => (i, i))

lemma diagSet_matching (N k : ℕ) : IsMatching (diagSet N k) := by
  intro e he e' he' h
  simp only [diagSet, mem_image, mem_filter, mem_univ, true_and] at he he'
  obtain ⟨i, -, rfl⟩ := he
  obtain ⟨i', -, rfl⟩ := he'
  rcases h with h | h <;> simp only at h <;> rw [h]

lemma diagSet_card {N k : ℕ} (hk : k ≤ N) : (diagSet N k).card = k := by
  rw [diagSet, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1),
    card_filter_lt hk]

lemma diagMoment_eq (N k : ℕ) :
    diagMoment N k = permExp N (fun g => ∏ e ∈ diagSet N k, centered N (entry e) g) := by
  unfold diagMoment diagSet
  congr 1
  funext g
  rw [Finset.prod_image]
  intro a _ b _ h
  exact (Prod.ext_iff.mp h).1

theorem singleton_binomial' (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / (N : ℝ)) ^ (k - j) /
      (N.descFactorial j : ℝ) := by
  rw [diagMoment_eq, matching_singletons' _ (diagSet_matching N k), diagSet_card hk]

theorem diagMoment_eq_H' (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = Hfun N 0 (fun _ : Fin k => 1) := by
  rw [singleton_binomial' N k hk]
  unfold Hfun
  have h1 : ∀ C ∈ (univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ (k - C.card) * (1 / (N.descFactorial (0 + ∑ _t ∈ C, 1) : ℝ)) *
        ∏ _t ∈ univ \ C, (1 / (N.descFactorial 1 : ℝ)) =
      (fun j : ℕ => (-1 : ℝ) ^ (k - j) * (1 / (N.descFactorial j : ℝ)) *
        (1 / (N : ℝ)) ^ (k - j)) C.card := by
    intro C _
    simp only [Finset.sum_const, smul_eq_mul, mul_one, zero_add, Finset.prod_const,
      Finset.card_univ_diff, Fintype.card_fin, Nat.descFactorial_one]
  rw [Finset.sum_congr rfl h1]
  refine Eq.trans ?_ (Finset.sum_powerset_apply_card (fun j : ℕ =>
    (-1 : ℝ) ^ (k - j) * (1 / (N.descFactorial j : ℝ)) * (1 / (N : ℝ)) ^ (k - j))).symm
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  have : (-1 / (N : ℝ)) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (1 / (N : ℝ)) ^ (k - j) := by
    rw [← mul_pow]; congr 1; ring
  rw [this]; ring

end CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026
open Finset

theorem solution (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = Hfun N 0 (fun _ : Fin k => 1) :=
  Thm.diagMoment_eq_H' N k hk
