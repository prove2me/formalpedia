-- Prove2me | solution 1 for CardinCollinsNagatsu2026.bernoulli_ratio_limit
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:07:54.591888+00:00
-- url     : https://prove2.me/submissions/d7bf8528-3876-4c20-87f5-1a05bbfc39ee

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

/-- The first `k` diagonal positions. -/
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

theorem diagMoment_two' (N : ℕ) (hN : 2 ≤ N) :
    diagMoment N 2 = 1 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
  rw [singleton_binomial' N 2 hN]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have d2 : (N.descFactorial 2 : ℝ) = N * (N - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, d2,
    Nat.descFactorial_one, Nat.descFactorial_zero]
  have hne : (N : ℝ) ≠ 0 := by linarith
  have hne1 : (N : ℝ) - 1 ≠ 0 := by linarith
  norm_num [Nat.choose]
  field_simp
  ring

theorem ex_diag_three' {N : ℕ} (hN : 3 ≤ N) :
    diagMoment N 3 = 4 / ((N : ℝ) ^ 3 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  rw [singleton_binomial' N 3 hN]
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have d2 : (N.descFactorial 2 : ℝ) = N * (N - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  have d3 : (N.descFactorial 3 : ℝ) = N * (N - 1) * (N - 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ, Nat.cast_mul, d2]
    push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    d3, d2, Nat.descFactorial_one, Nat.descFactorial_zero]
  have hne : (N : ℝ) ≠ 0 := by linarith
  have hne1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (N : ℝ) - 2 ≠ 0 := by linarith
  norm_num [Nat.choose]
  field_simp
  ring

theorem power_matching' {N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin N × Fin N))
    (ℓ : Fin N × Fin N → ℕ) :
    gMoment N E ℓ = by classical exact
      ∑ E' ∈ (E.powerset.filter (fun E' => IsMatching E')),
        1 / (N.descFactorial E'.card : ℝ) * (∏ e ∈ E', alphaCoef N (ℓ e)) *
          ∏ e ∈ E \ E', (-1 / (N : ℝ)) ^ (ℓ e) := by
  classical
  unfold gMoment
  have h1 : ∀ g, ∏ e ∈ E, (centered N (entry e) g) ^ (ℓ e) =
      ∑ A ∈ E.powerset, monomial A g * ((∏ e ∈ A, alphaCoef N (ℓ e)) *
        ∏ e ∈ E \ A, (-1 / (N : ℝ)) ^ (ℓ e)) := by
    intro g
    have h : ∀ e ∈ E, (centered N (entry e) g) ^ (ℓ e) =
        alphaCoef N (ℓ e) * entry e g + (-1 / (N : ℝ)) ^ (ℓ e) :=
      fun e _ => (power_reduction' hN e (ℓ e) g).2
    rw [Finset.prod_congr rfl h, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, monomial_eq_prod]
    ring
  simp only [h1]
  rw [permExp_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']
  split_ifs with hA
  · rw [matchProb_of_matching hA]; ring
  · rw [matchProb_of_not_matching hA]; ring

/-! ### The recurrence for `a_k(N)` via forward differences -/

/-- `t_j = N^j / (N)_j`. -/
noncomputable def tseq (N : ℕ) (j : ℕ) : ℝ := (N : ℝ) ^ j / (N.descFactorial j : ℝ)

lemma tseq_rel {N j : ℕ} (hj : j < N) : ((N : ℝ) - j) * tseq N (j + 1) = N * tseq N j := by
  unfold tseq
  have h1 : (N.descFactorial (j + 1) : ℝ) = ((N : ℝ) - j) * (N.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub hj.le]; ring
  have h2 : (N.descFactorial j : ℝ) ≠ 0 := by
    have : N.descFactorial j ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have h3 : (N : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < N := by exact_mod_cast hj
    linarith
  rw [h1, pow_succ]
  field_simp

/-- Iterated forward differences. -/
noncomputable def fd (t : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := (fwdDiff 1)^[k] t

lemma fd_zero (t : ℕ → ℝ) (j : ℕ) : fd t 0 j = t j := rfl

lemma fd_succ (t : ℕ → ℝ) (k j : ℕ) : fd t (k + 1) j = fd t k (j + 1) - fd t k j := by
  unfold fd
  rw [Function.iterate_succ_apply']
  rfl

lemma fd_rel0 {N j : ℕ} (hj : j < N) :
    ((N : ℝ) - j) * fd (tseq N) 1 j = j * fd (tseq N) 0 j := by
  have e := fd_succ (tseq N) 0 j
  rw [fd_zero, fd_zero] at e
  rw [e, fd_zero]
  linear_combination tseq_rel hj

lemma fd_rel {N : ℕ} (k : ℕ) : ∀ j : ℕ, j + k + 1 < N →
    ((N : ℝ) - j) * fd (tseq N) (k + 2) j =
      ((k : ℝ) + 1) * fd (tseq N) (k + 1) (j + 1) + j * fd (tseq N) (k + 1) j +
        ((k : ℝ) + 1) * fd (tseq N) k (j + 1) := by
  induction k with
  | zero =>
    intro j hj
    have A := fd_rel0 (N := N) (j := j + 1) (by omega)
    have B := fd_rel0 (N := N) (j := j) (by omega)
    have e1 := fd_succ (tseq N) 1 j
    have e3 := fd_succ (tseq N) 0 j
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - (j : ℝ) * e3
  | succ k ih =>
    intro j hj
    have A := ih (j + 1) (by omega)
    have B := ih j (by omega)
    have e1 := fd_succ (tseq N) (k + 2) j
    have e2 := fd_succ (tseq N) (k + 1) (j + 1)
    have e3 := fd_succ (tseq N) (k + 1) j
    have e4 := fd_succ (tseq N) k (j + 1)
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - ((k : ℝ) + 1) * e2 - (j : ℝ) * e3 -
      ((k : ℝ) + 1) * e4

lemma fd_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * fd (tseq N) (m + 2) 0 =
      2 * ((m : ℝ) + 1) * fd (tseq N) (m + 1) 0 + ((m : ℝ) + 1) * fd (tseq N) m 0 := by
  have R := fd_rel (N := N) m 0 (by omega)
  have e1 := fd_succ (tseq N) (m + 1) 0
  have e2 := fd_succ (tseq N) m 0
  push_cast at R
  linear_combination R - ((m : ℝ) + 1) * e1 - ((m : ℝ) + 1) * e2

lemma diag_eq_fd {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    diagMoment N k = fd (tseq N) k 0 / (N : ℝ) ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [singleton_binomial' N k hk]
  unfold fd
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have e : (-1 / (N : ℝ)) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (N : ℝ) ^ j / (N : ℝ) ^ k := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hN0) (pow_ne_zero _ hN0), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hjk]
  rw [e]
  simp only [zsmul_eq_mul, zero_add, smul_eq_mul, mul_one]
  unfold tseq
  push_cast
  ring

theorem singleton_recurrence' (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    diagMoment N k = 2 * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - k + 1)) * diagMoment N (k - 1) +
      ((k : ℝ) - 1) / ((N : ℝ) ^ 2 * ((N : ℝ) - k + 1)) * diagMoment N (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  have hN1 : 1 ≤ N := by omega
  rw [diag_eq_fd hkN hN1, diag_eq_fd (by omega : m + 1 ≤ N) hN1, diag_eq_fd (by omega : m ≤ N) hN1]
  have R := fd_rec (N := N) (m := m) hkN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hlt : ((m : ℝ) + 2) ≤ N := by exact_mod_cast hkN
  have hD : (N : ℝ) - (m + 1) ≠ 0 := by linarith
  have hD' : (N : ℝ) - ((m : ℝ) + 2) + 1 ≠ 0 := by linarith
  have hx : fd (tseq N) (m + 2) 0 =
      (2 * ((m : ℝ) + 1) * fd (tseq N) (m + 1) 0 + ((m : ℝ) + 1) * fd (tseq N) m 0) /
        ((N : ℝ) - (m + 1)) := by
    rw [eq_div_iff hD]; linear_combination R
  rw [hx]
  push_cast
  field_simp
  ring

theorem diagMoment_nonneg' (N k : ℕ) (hk : k ≤ N) : 0 ≤ diagMoment N k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [singleton_binomial' N 0 hk]
        simp
      · rw [singleton_binomial' N 1 hk]
        have hN0 : (N : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hk
          linarith
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
        field_simp
        norm_num
    · rw [singleton_recurrence' N k hk2 hk]
      have h1 := ih (k - 1) (by omega) (by omega)
      have h2 := ih (k - 2) (by omega) (by omega)
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
      have hNpos : (0 : ℝ) < N := by linarith
      have hD : (0 : ℝ) < (N : ℝ) - k + 1 := by linarith
      have c1 : 0 ≤ 2 * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - k + 1)) :=
        div_nonneg (by linarith) (by positivity)
      have c2 : 0 ≤ ((k : ℝ) - 1) / ((N : ℝ) ^ 2 * ((N : ℝ) - k + 1)) :=
        div_nonneg (by linarith) (by positivity)
      exact add_nonneg (mul_nonneg c1 h1) (mul_nonneg c2 h2)

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset
open scoped Nat

noncomputable def Dk (N k : ℕ) : ℝ := fd (tseq N) k 0

lemma Dk_zero (N : ℕ) : Dk N 0 = 1 := by simp [Dk, fd_zero, tseq]

lemma Dk_one {N : ℕ} (hN : 1 ≤ N) : Dk N 1 = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold Dk
  rw [fd_succ, fd_zero, fd_zero]
  simp [tseq, hN0]

lemma Dk_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * Dk N (m + 2) = ((m : ℝ) + 1) * (2 * Dk N (m + 1) + Dk N m) := by
  have := fd_rec (N := N) (m := m) hm
  unfold Dk
  linarith

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

/-! ### The Bernoulli moment factorises -/

lemma bernExp_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : ι → Bool → ℝ) :
    bernExp p (fun x => ∏ i, f i (x i)) = ∏ i, (p * f i true + (1 - p) * f i false) := by
  unfold bernExp
  have h : ∀ x : ι → Bool, (∏ i, if x i then p else 1 - p) * ∏ i, f i (x i) =
      ∏ i, ((if x i then p else 1 - p) * f i (x i)) := by
    intro x; rw [Finset.prod_mul_distrib]
  simp only [h]
  refine (Fintype.prod_sum (fun i (b : Bool) => (if b then p else 1 - p) * f i b)).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

lemma hMoment_eq (N : ℕ) (E : Finset (Fin N × Fin N)) (ℓ : Fin N × Fin N → ℕ) :
    hMoment N E ℓ = ∏ e ∈ E, betaCoef N (ℓ e) := by
  unfold hMoment
  refine (bernExp_prod (1 / (N : ℝ))
    (fun (e : E) b => ((if b then (1 : ℝ) else 0) - 1 / (N : ℝ)) ^ (ℓ e))).trans ?_
  rw [← Finset.prod_coe_sort E (fun e => betaCoef N (ℓ e))]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold betaCoef
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [show (0 : ℝ) - 1 / N = -1 / N by ring]

/-! ### The permutation moment of a matching -/

lemma gMoment_matching {N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin N × Fin N)) (hE : IsMatching E)
    (ℓ : Fin N × Fin N → ℕ) :
    gMoment N E ℓ = ∑ A ∈ E.powerset, tseq N A.card * (∏ e ∈ A, alphaCoef N (ℓ e) / N) *
      ∏ e ∈ E \ A, (-1 / (N : ℝ)) ^ (ℓ e) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [power_matching' hN E ℓ]
  rw [Finset.filter_true_of_mem
    (fun A hA => isMatching_subset (Finset.mem_powerset.mp hA) hE)]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAc : A.card ≤ N :=
    (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans (card_le_of_matching E hE)
  have hdf : (N.descFactorial A.card : ℝ) ≠ 0 := by
    have : N.descFactorial A.card ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  rw [Finset.prod_div_distrib, Finset.prod_const]
  unfold tseq
  field_simp

/-! ### Newton expansion of a weighted subset sum -/

lemma fd_shift (t : ℕ → ℝ) (k : ℕ) : ∀ j, fd (fun i => t (i + 1)) k j = fd t k (j + 1) := by
  induction k with
  | zero => intro j; rfl
  | succ k ih => intro j; rw [fd_succ, fd_succ, ih, ih]

lemma expansion {ι : Type*} [DecidableEq ι] (x d : ι → ℝ) (E : Finset ι) : ∀ t : ℕ → ℝ,
    ∑ A ∈ E.powerset, t A.card * (∏ e ∈ A, x e) * ∏ e ∈ E \ A, d e =
      ∑ B ∈ E.powerset, fd t B.card 0 * (∏ e ∈ B, x e) * ∏ e ∈ E \ B, (x e + d e) := by
  induction E using Finset.induction_on with
  | empty => intro t; simp [fd_zero]
  | insert a s ha ih =>
    intro t
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha]
    have hL : ∀ A ∈ s.powerset, t A.card * (∏ e ∈ A, x e) * ∏ e ∈ insert a s \ A, d e =
        d a * (t A.card * (∏ e ∈ A, x e) * ∏ e ∈ s \ A, d e) := by
      intro A hA
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.insert_sdiff_of_notMem _ haA, Finset.prod_insert (by simp [ha])]
      ring
    have hL2 : ∀ A ∈ s.powerset, t (insert a A).card * (∏ e ∈ insert a A, x e) *
          ∏ e ∈ insert a s \ insert a A, d e =
        x a * (t (A.card + 1) * (∏ e ∈ A, x e) * ∏ e ∈ s \ A, d e) := by
      intro A hA
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_notMem haA, Finset.prod_insert haA, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem ha]
      ring
    have hR : ∀ B ∈ s.powerset, fd t B.card 0 * (∏ e ∈ B, x e) *
          ∏ e ∈ insert a s \ B, (x e + d e) =
        (x a + d a) * (fd t B.card 0 * (∏ e ∈ B, x e) * ∏ e ∈ s \ B, (x e + d e)) := by
      intro B hB
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      rw [Finset.insert_sdiff_of_notMem _ haB, Finset.prod_insert (by simp [ha])]
      ring
    have hR2 : ∀ B ∈ s.powerset, fd t (insert a B).card 0 * (∏ e ∈ insert a B, x e) *
          ∏ e ∈ insert a s \ insert a B, (x e + d e) =
        x a * (fd (fun i => t (i + 1)) B.card 0 * (∏ e ∈ B, x e) *
            ∏ e ∈ s \ B, (x e + d e)) -
          x a * (fd t B.card 0 * (∏ e ∈ B, x e) * ∏ e ∈ s \ B, (x e + d e)) := by
      intro B hB
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      rw [Finset.card_insert_of_notMem haB, Finset.prod_insert haB, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem ha, fd_succ, fd_shift]
      ring
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hL2, Finset.sum_congr rfl hR,
      Finset.sum_congr rfl hR2, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [ih t, ih (fun i => t (i + 1))]
    ring

/-! ### The coefficients `α_ℓ / N`, `β_ℓ` and their ratio -/

/-- `q_ℓ = (α_ℓ / N) / β_ℓ`. -/
noncomputable def qc (N L : ℕ) : ℝ := alphaCoef N L / N / betaCoef N L

lemma coef_forms {N : ℕ} (hN : 4 ≤ N) (L : ℕ) (hL : 2 ≤ L) :
    0 < betaCoef N L ∧
    ((N : ℝ) - 2) / ((N : ℝ) - 1) ≤ qc N L ∧
    qc N L ≤ 1 + 1 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  unfold qc alphaCoef betaCoef
  generalize (N : ℝ) = n at hn ⊢
  have hn0 : (0 : ℝ) < n := by linarith
  have hu0 : 0 < (1 / n) ^ L := by positivity
  have e1 : (1 - 1 / n) ^ L = (n - 1) ^ L * (1 / n) ^ L := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : (-1 / n) ^ L = (-1) ^ L * (1 / n) ^ L := by
    rw [← mul_pow]; congr 1; ring
  have hM2 : (n - 1) ^ 2 ≤ (n - 1) ^ L := pow_le_pow_right₀ (by linarith) hL
  rw [e1, e2]
  generalize (1 / n) ^ L = u at hu0
  rcases Nat.even_or_odd L with hev | hodd
  · rw [hev.neg_one_pow]
    generalize (n - 1) ^ L = M at hM2
    have hM1 : 0 < M - 1 := by nlinarith
    have hpos : 0 < 1 / n * (M * u) + (1 - 1 / n) * (1 * u) := by
      have : 0 < 1 - 1 / n := by
        rw [sub_pos, div_lt_one hn0]; linarith
      have hM0 : 0 < M := by linarith
      positivity
    have e : (M * u - 1 * u) / n / (1 / n * (M * u) + (1 - 1 / n) * (1 * u)) =
        (M - 1) / (M + (n - 1)) := by
      rw [div_eq_div_iff hpos.ne' (by linarith)]
      field_simp
    refine ⟨hpos, ?_, ?_⟩
    · rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [e]
      have h1 : (M - 1) / (M + (n - 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have h2 : 0 ≤ 1 / ((n - 1) * (n - 2)) := by
        apply div_nonneg zero_le_one
        apply mul_nonneg <;> linarith
      linarith
  · rw [hodd.neg_one_pow]
    have hL3 : 3 ≤ L := by obtain ⟨k, hk⟩ := hodd; omega
    have hM3 : (n - 1) ^ 3 ≤ (n - 1) ^ L := pow_le_pow_right₀ (by linarith) hL3
    generalize (n - 1) ^ L = M at hM2 hM3
    have hMn : 0 < M - (n - 1) := by nlinarith
    have hpos : 0 < 1 / n * (M * u) + (1 - 1 / n) * (-1 * u) := by
      have e0 : 1 / n * (M * u) + (1 - 1 / n) * (-1 * u) = (M - (n - 1)) * u / n := by
        field_simp
        ring
      rw [e0]
      positivity
    have e : (M * u - -1 * u) / n / (1 / n * (M * u) + (1 - 1 / n) * (-1 * u)) =
        (M + 1) / (M - (n - 1)) := by
      rw [div_eq_div_iff hpos.ne' hMn.ne']
      field_simp
      ring
    have hP : 0 < (n - 1) * (n - 2) := by apply mul_pos <;> linarith
    refine ⟨hpos, ?_, ?_⟩
    · rw [e]
      have h1 : 1 ≤ (M + 1) / (M - (n - 1)) := by
        rw [one_le_div hMn]; linarith
      have h2 : (n - 2) / (n - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    · have hPne := hP.ne'
      have e5 : 1 + 1 / ((n - 1) * (n - 2)) = ((n - 1) * (n - 2) + 1) / ((n - 1) * (n - 2)) := by
        rw [eq_div_iff hPne, add_mul, one_mul, one_div, inv_mul_cancel₀ hPne]
      rw [e, e5, div_le_div_iff₀ hMn hP]
      nlinarith

lemma beta_eq (N L : ℕ) :
    alphaCoef N L / N + (-1 / (N : ℝ)) ^ L = betaCoef N L := by
  unfold alphaCoef betaCoef
  ring

lemma Dk_nonneg {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : 0 ≤ Dk N k := by
  have h := diagMoment_nonneg' N k hk
  rw [diag_eq_fd hk hN] at h
  have hN0 : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  unfold Dk
  by_contra hneg
  rw [not_le] at hneg
  have := div_neg_of_neg_of_pos hneg hN0
  linarith

lemma Dk_two {N : ℕ} (hN : 2 ≤ N) : Dk N 2 = 1 / ((N : ℝ) - 1) := by
  have h := Dk_rec (N := N) (m := 0) (by omega)
  rw [Dk_one (by omega), Dk_zero] at h
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hne : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [eq_div_iff hne]
  push_cast at h
  linarith

/-- The ratio `g_N / h_N` as a positive combination of products of the `q_e`. -/
lemma ratio_expansion {N : ℕ} (hN : 4 ≤ N) (E : Finset (Fin N × Fin N)) (hE : IsMatching E)
    (ℓ : Fin N × Fin N → ℕ) (hℓ : ∀ e ∈ E, 2 ≤ ℓ e) :
    gMoment N E ℓ / hMoment N E ℓ =
      ∑ B ∈ E.powerset, Dk N B.card * ∏ e ∈ B, qc N (ℓ e) := by
  classical
  rw [gMoment_matching (by omega) E hE ℓ,
    expansion (fun e => alphaCoef N (ℓ e) / N) (fun e => (-1 / (N : ℝ)) ^ (ℓ e)) E (tseq N),
    hMoment_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hB' := Finset.mem_powerset.mp hB
  have hβ : ∀ e ∈ E, betaCoef N (ℓ e) ≠ 0 := fun e he => (coef_forms hN _ (hℓ e he)).1.ne'
  have e1 : ∏ e ∈ E \ B, (alphaCoef N (ℓ e) / N + (-1 / (N : ℝ)) ^ (ℓ e)) =
      ∏ e ∈ E \ B, betaCoef N (ℓ e) :=
    Finset.prod_congr rfl fun e _ => beta_eq N (ℓ e)
  rw [e1, ← Finset.prod_sdiff hB']
  unfold qc Dk
  have e2 : ∏ e ∈ B, alphaCoef N (ℓ e) / (N : ℝ) / betaCoef N (ℓ e) =
      (∏ e ∈ B, alphaCoef N (ℓ e) / (N : ℝ)) / ∏ e ∈ B, betaCoef N (ℓ e) :=
    Finset.prod_div_distrib _ _
  rw [e2]
  have h1 : ∏ e ∈ E \ B, betaCoef N (ℓ e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he => hβ e (Finset.mem_sdiff.mp he).1
  have h2 : ∏ e ∈ B, betaCoef N (ℓ e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he => hβ e (hB' he)
  generalize (∏ e ∈ B, alphaCoef N (ℓ e) / (N : ℝ)) = P
  generalize (∏ e ∈ E \ B, betaCoef N (ℓ e)) = R at h1
  generalize (∏ e ∈ B, betaCoef N (ℓ e)) = Q at h2
  field_simp

theorem bernoulli_domination' {N : ℕ} (hN : 4 ≤ N) (E : Finset (Fin N × Fin N))
    (hE : IsMatching E) (ℓ : Fin N × Fin N → ℕ) (hℓ : ∀ e ∈ E, 2 ≤ ℓ e) :
    0 < hMoment N E ℓ ∧
      1 + (E.card.choose 2 : ℝ) * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) - 1) ^ 3 ≤
        gMoment N E ℓ / hMoment N E ℓ := by
  classical
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : E.card ≤ N := card_le_of_matching E hE
  have hq0nn : (0 : ℝ) ≤ ((N : ℝ) - 2) / ((N : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hq0 : ∀ e ∈ E, ((N : ℝ) - 2) / ((N : ℝ) - 1) ≤ qc N (ℓ e) :=
    fun e he => (coef_forms hN _ (hℓ e he)).2.1
  have hqnn : ∀ e ∈ E, 0 ≤ qc N (ℓ e) := fun e he => hq0nn.trans (hq0 e he)
  constructor
  · rw [hMoment_eq]
    exact Finset.prod_pos fun e he => (coef_forms hN _ (hℓ e he)).1
  · rw [ratio_expansion hN E hE ℓ hℓ, Finset.sum_powerset]
    have inner : ∀ j ∈ range (E.card + 1),
        ∑ B ∈ powersetCard j E, Dk N B.card * ∏ e ∈ B, qc N (ℓ e) =
          Dk N j * ∑ B ∈ powersetCard j E, ∏ e ∈ B, qc N (ℓ e) := by
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [(Finset.mem_powersetCard.mp hB).2]
    rw [Finset.sum_congr rfl inner]
    have term_nonneg : ∀ j ∈ range (E.card + 1),
        0 ≤ Dk N j * ∑ B ∈ powersetCard j E, ∏ e ∈ B, qc N (ℓ e) := by
      intro j hj
      have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
      refine mul_nonneg (Dk_nonneg (by omega) hjN) (Finset.sum_nonneg fun B hB => ?_)
      exact Finset.prod_nonneg fun e he => hqnn e ((Finset.mem_powersetCard.mp hB).1 he)
    rcases Nat.lt_or_ge E.card 2 with h2 | h2
    · rw [Nat.choose_eq_zero_of_lt h2]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      calc (1 : ℝ) = Dk N 0 * ∑ B ∈ powersetCard 0 E, ∏ e ∈ B, qc N (ℓ e) := by
            simp [Dk_zero]
        _ ≤ _ := Finset.single_le_sum term_nonneg (by simp)
    · have hsub : ({0, 2} : Finset ℕ) ⊆ range (E.card + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]
        omega
      refine le_trans ?_
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => term_nonneg j hj))
      rw [Finset.sum_pair (by norm_num)]
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, Dk_zero,
        mul_one]
      have hS : (E.card.choose 2 : ℝ) * (((N : ℝ) - 2) / ((N : ℝ) - 1)) ^ 2 ≤
          ∑ B ∈ powersetCard 2 E, ∏ e ∈ B, qc N (ℓ e) := by
        rw [← Finset.card_powersetCard 2 E, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun B hB => ?_
        obtain ⟨hBE, hBc⟩ := Finset.mem_powersetCard.mp hB
        rw [← hBc, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => hq0nn) (fun e he => hq0 e (hBE he))
      rw [Dk_two (by omega)]
      have hne : (N : ℝ) - 1 ≠ 0 := by linarith
      have e3 : (E.card.choose 2 : ℝ) * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) - 1) ^ 3 =
          1 / ((N : ℝ) - 1) * ((E.card.choose 2 : ℝ) * (((N : ℝ) - 2) / ((N : ℝ) - 1)) ^ 2) := by
        field_simp
      rw [e3]
      have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
        apply div_nonneg zero_le_one; linarith
      have := mul_le_mul_of_nonneg_left hS hpos
      linarith

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

/-! ### Comparison of `g_N / h_N` with `t_m = N^m / (N)_m` -/

/-- Newton's forward-difference formula, in subset form. -/
lemma tseq_eq_sum {ι : Type*} [DecidableEq ι] (E : Finset ι) (t : ℕ → ℝ) :
    t E.card = ∑ B ∈ E.powerset, fd t B.card 0 := by
  have h := expansion (fun _ : ι => (1 : ℝ)) (fun _ => (0 : ℝ)) E t
  simp only [Finset.prod_const_one, mul_one, add_zero] at h
  rw [← h, Finset.sum_eq_single E]
  · simp
  · intro A hA hne
    have hne' : (E \ A).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hEA
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hA) hEA)
    rw [Finset.prod_const, zero_pow (Finset.card_pos.mpr hne').ne', mul_zero]
  · intro h'
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h'

lemma prod_q_bounds {N : ℕ} (hN : 4 ≤ N) (E : Finset (Fin N × Fin N)) (hm : E.card ≤ N)
    (q : Fin N × Fin N → ℝ)
    (hq0 : ∀ e ∈ E, ((N : ℝ) - 2) / ((N : ℝ) - 1) ≤ q e)
    (hq1 : ∀ e ∈ E, q e ≤ 1 + 1 / (((N : ℝ) - 1) * ((N : ℝ) - 2)))
    (B : Finset (Fin N × Fin N)) (hB : B ⊆ E) :
    |∏ e ∈ B, q e - 1| ≤ 2 * (E.card : ℝ) / N := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hBm : (B.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hB
  have hmN : (E.card : ℝ) ≤ N := by exact_mod_cast hm
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  generalize (N : ℝ) = n at hn hmN hq0 hq1 ⊢
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0nn : (0 : ℝ) ≤ (n - 2) / (n - 1) := div_nonneg (by linarith) (by linarith)
  have hP : 0 < (n - 1) * (n - 2) := by apply mul_pos <;> linarith
  rw [abs_le]
  constructor
  · have h1 : ((n - 2) / (n - 1)) ^ B.card ≤ ∏ e ∈ B, q e := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hq0nn) (fun e he => hq0 e (hB he))
    have hge : (-2 : ℝ) ≤ -1 / (n - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 := one_add_mul_le_pow hge B.card
    have h3 : 1 + -1 / (n - 1) = (n - 2) / (n - 1) := by
      have : n - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [h3] at h2
    have h5 : 1 / (n - 1) ≤ 2 / n := by
      rw [div_le_div_iff₀ (by linarith) hn0]; linarith
    have h4 : (B.card : ℝ) * (1 / (n - 1)) ≤ 2 * (E.card : ℝ) / n := by
      calc (B.card : ℝ) * (1 / (n - 1)) ≤ (E.card : ℝ) * (2 / n) :=
            mul_le_mul hBm h5 (by apply div_nonneg zero_le_one; linarith) hE0
        _ = 2 * (E.card : ℝ) / n := by ring
    have h6 : (B.card : ℝ) * (-1 / (n - 1)) = -((B.card : ℝ) * (1 / (n - 1))) := by ring
    linarith
  · have hu0 : 0 ≤ 1 / ((n - 1) * (n - 2)) := by positivity
    have hu : n * (1 / ((n - 1) * (n - 2))) ≤ 2 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ hP (by norm_num)]
      nlinarith
    generalize 1 / ((n - 1) * (n - 2)) = u at hu0 hu hq1
    have h1 : ∏ e ∈ B, q e ≤ (1 + u) ^ B.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun e he => hq0nn.trans (hq0 e (hB he)))
        (fun e he => hq1 e (hB he))
    have h2 : (1 + u) ^ B.card ≤ (1 + u) ^ E.card :=
      pow_le_pow_right₀ (by linarith) (Finset.card_le_card hB)
    have h3 : (1 + u) ^ E.card ≤ Real.exp ((E.card : ℝ) * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) _
    have hy0 : 0 ≤ (E.card : ℝ) * u := mul_nonneg hE0 hu0
    have hy : (E.card : ℝ) * u ≤ 2 / 3 := le_trans (mul_le_mul_of_nonneg_right hmN hu0) hu
    have h4 : Real.exp ((E.card : ℝ) * u) ≤ 1 / (1 - (E.card : ℝ) * u) :=
      Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)
    have h5 : 1 / (1 - (E.card : ℝ) * u) ≤ 1 + 3 * ((E.card : ℝ) * u) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h7 : 3 * u ≤ 2 / n := by
      rw [le_div_iff₀ hn0]; linarith
    have h6 : 3 * ((E.card : ℝ) * u) ≤ 2 * (E.card : ℝ) / n := by
      calc 3 * ((E.card : ℝ) * u) = (E.card : ℝ) * (3 * u) := by ring
        _ ≤ (E.card : ℝ) * (2 / n) := mul_le_mul_of_nonneg_left h7 hE0
        _ = 2 * (E.card : ℝ) / n := by ring
    linarith

lemma ratio_close {N : ℕ} (hN : 4 ≤ N) (E : Finset (Fin N × Fin N)) (hE : IsMatching E)
    (ℓ : Fin N × Fin N → ℕ) (hℓ : ∀ e ∈ E, 2 ≤ ℓ e) :
    |gMoment N E ℓ / hMoment N E ℓ - tseq N E.card| ≤
      2 * (E.card : ℝ) / N * tseq N E.card := by
  classical
  have hm := card_le_of_matching E hE
  have ht : tseq N E.card = ∑ B ∈ E.powerset, Dk N B.card := tseq_eq_sum E (tseq N)
  rw [ratio_expansion hN E hE ℓ hℓ, ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B hB => ?_)
  have hB' := Finset.mem_powerset.mp hB
  have hD : 0 ≤ Dk N B.card := Dk_nonneg (by omega) ((Finset.card_le_card hB').trans hm)
  have hb := prod_q_bounds hN E hm (fun e => qc N (ℓ e))
    (fun e he => (coef_forms hN _ (hℓ e he)).2.1)
    (fun e he => (coef_forms hN _ (hℓ e he)).2.2) B hB'
  rw [show Dk N B.card * ∏ e ∈ B, qc N (ℓ e) - Dk N B.card =
    Dk N B.card * (∏ e ∈ B, qc N (ℓ e) - 1) by ring, abs_mul, abs_of_nonneg hD]
  calc Dk N B.card * |∏ e ∈ B, qc N (ℓ e) - 1| ≤ Dk N B.card * (2 * (E.card : ℝ) / N) :=
        mul_le_mul_of_nonneg_left hb hD
    _ = 2 * (E.card : ℝ) / N * Dk N B.card := by ring

theorem bernoulli_ratio_uniform' :
    ∃ C : ℝ, ∀ N : ℕ, 4 ≤ N → ∀ (E : Finset (Fin N × Fin N)), IsMatching E →
      ∀ ℓ : Fin N × Fin N → ℕ, (∀ e ∈ E, 2 ≤ ℓ e) →
        |gMoment N E ℓ / hMoment N E ℓ - (N : ℝ) ^ E.card / (N.descFactorial E.card : ℝ)| ≤
          C * (E.card : ℝ) / N * ((N : ℝ) ^ E.card / (N.descFactorial E.card : ℝ)) :=
  ⟨2, fun N hN E hE ℓ hℓ => ratio_close hN E hE ℓ hℓ⟩

/-! ### Exponential bounds for `t_m` -/

lemma tseq_zero (N : ℕ) : tseq N 0 = 1 := by simp [tseq]

lemma tseq_succ {N m : ℕ} (hm : m < N) :
    tseq N (m + 1) = (N : ℝ) / ((N : ℝ) - m) * tseq N m := by
  have h := tseq_rel hm
  have hlt : (m : ℝ) < N := by exact_mod_cast hm
  have hne : (N : ℝ) - m ≠ 0 := by linarith
  field_simp
  linarith

lemma tseq_nonneg (N m : ℕ) : 0 ≤ tseq N m := by unfold tseq; positivity

lemma tseq_lower {N : ℕ} : ∀ m ≤ N,
    Real.exp ((m : ℝ) * ((m : ℝ) - 1) / (2 * N)) ≤ tseq N m := by
  intro m
  induction m with
  | zero => intro _; simp [tseq_zero]
  | succ m ih =>
    intro hm
    have hlt : (m : ℝ) < N := by exact_mod_cast (by omega : m < N)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (Nat.cast_nonneg m) hlt
    have h1 := ih (by omega)
    rw [tseq_succ (by omega)]
    have e : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / (2 * N) =
        (m : ℝ) / N + (m : ℝ) * ((m : ℝ) - 1) / (2 * N) := by
      push_cast
      field_simp
      ring
    rw [e, Real.exp_add]
    have h2 : Real.exp ((m : ℝ) / N) ≤ (N : ℝ) / ((N : ℝ) - m) := by
      have h3 : 1 - (m : ℝ) / N ≤ Real.exp (-((m : ℝ) / N)) := by
        have := Real.add_one_le_exp (-((m : ℝ) / N))
        linarith
      have h4 : 0 < 1 - (m : ℝ) / N := by
        rw [sub_pos, div_lt_one hN0]; exact hlt
      have h5 : (N : ℝ) / ((N : ℝ) - m) = (1 - (m : ℝ) / N)⁻¹ := by
        have : (N : ℝ) - m ≠ 0 := by linarith
        field_simp
      rw [h5, ← inv_inv (Real.exp ((m : ℝ) / N)), ← Real.exp_neg]
      exact inv_anti₀ h4 h3
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h2)

lemma tseq_upper {N K : ℕ} (hK : K < N) : ∀ m ≤ K,
    tseq N m ≤ Real.exp ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) - K))) := by
  have hKN : (K : ℝ) < N := by exact_mod_cast hK
  have hd : 0 < (N : ℝ) - K := by linarith
  intro m
  induction m with
  | zero => intro _; simp [tseq_zero]
  | succ m ih =>
    intro hm
    have hmK : (m : ℝ) < K := by exact_mod_cast (by omega : m < K)
    have hlt : (m : ℝ) < N := by linarith
    have h1 := ih (by omega)
    rw [tseq_succ (by omega)]
    have e : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / (2 * ((N : ℝ) - K)) =
        (m : ℝ) / ((N : ℝ) - K) + (m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) - K)) := by
      push_cast
      field_simp
      ring
    rw [e, Real.exp_add]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (N : ℝ) / ((N : ℝ) - m) ≤ Real.exp ((m : ℝ) / ((N : ℝ) - K)) := by
      have h3 : (N : ℝ) / ((N : ℝ) - m) = (m : ℝ) / ((N : ℝ) - m) + 1 := by
        have : (N : ℝ) - m ≠ 0 := by linarith
        field_simp
        ring
      have h4 : (m : ℝ) / ((N : ℝ) - m) ≤ (m : ℝ) / ((N : ℝ) - K) :=
        div_le_div_of_nonneg_left hm0 hd (by linarith)
      rw [h3]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr h4)
    have hpos : 0 ≤ (N : ℝ) / ((N : ℝ) - m) := div_nonneg (by linarith) (by linarith)
    exact mul_le_mul h2 h1 (tseq_nonneg N m) (Real.exp_pos _).le

/-! ### Limits -/

lemma ratio_tendsto (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n)
    (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) (c : ℝ)
    (hm : Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
      Filter.atTop (nhds (Real.exp (c ^ 2 / 2))) := by
  have hNr : Filter.Tendsto (fun n => (Nn n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hNlim
  have hsq : Filter.Tendsto (fun n => Real.sqrt (Nn n)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hNr
  have hNpos : ∀ n, (0 : ℝ) < Nn n := fun n => by
    have := hN4 n
    exact_mod_cast (by omega : 0 < Nn n)
  have h_inv : Filter.Tendsto (fun n => (Real.sqrt (Nn n))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have h_mN : Filter.Tendsto (fun n => ((E n).card : ℝ) / Nn n) Filter.atTop (nhds 0) := by
    have h := hm.mul h_inv
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have hs : Real.sqrt (Nn n) ≠ 0 := (Real.sqrt_pos.mpr (hNpos n)).ne'
    have hss : Real.sqrt (Nn n) * Real.sqrt (Nn n) = (Nn n : ℝ) :=
      Real.mul_self_sqrt (hNpos n).le
    rw [← div_eq_mul_inv, div_div, hss]
  have h_low : Filter.Tendsto
      (fun n => ((E n).card : ℝ) * (((E n).card : ℝ) - 1) / (2 * Nn n))
      Filter.atTop (nhds (c ^ 2 / 2)) := by
    have h := ((hm.pow 2).sub h_mN).div_const 2
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hne := (hNpos n).ne'
    rw [div_pow, Real.sq_sqrt (hNpos n).le]
    field_simp
  have h_up : Filter.Tendsto
      (fun n => ((E n).card : ℝ) * (((E n).card : ℝ) - 1) / (2 * Nn n) /
        (1 - ((E n).card : ℝ) / Nn n))
      Filter.atTop (nhds (c ^ 2 / 2)) := by
    have h := h_low.div (tendsto_const_nhds.sub h_mN) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h
    exact h
  have h_t : Filter.Tendsto (fun n => tseq (Nn n) (E n).card) Filter.atTop
      (nhds (Real.exp (c ^ 2 / 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((Real.continuous_exp.tendsto _).comp h_low) ((Real.continuous_exp.tendsto _).comp h_up)
      ?_ ?_
    · exact Filter.Eventually.of_forall fun n =>
        tseq_lower _ (card_le_of_matching _ (hE n))
    · have hev : ∀ᶠ n in Filter.atTop, ((E n).card : ℝ) / Nn n < 1 :=
        h_mN.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [hev] with n hn
      have hlt' : ((E n).card : ℝ) < Nn n := by
        rwa [div_lt_one (hNpos n)] at hn
      have hlt : (E n).card < Nn n := by exact_mod_cast hlt'
      have h := tseq_upper hlt (E n).card le_rfl
      have e : ((E n).card : ℝ) * (((E n).card : ℝ) - 1) / (2 * ((Nn n : ℝ) - (E n).card)) =
          ((E n).card : ℝ) * (((E n).card : ℝ) - 1) / (2 * Nn n) /
            (1 - ((E n).card : ℝ) / Nn n) := by
        have h1 : (Nn n : ℝ) - (E n).card ≠ 0 := by linarith
        have h2 := (hNpos n).ne'
        have h3 : 1 - ((E n).card : ℝ) / Nn n ≠ 0 := by
          rw [sub_ne_zero]; exact hn.ne'
        field_simp
      rw [e] at h
      exact h
  have h_diff : Filter.Tendsto
      (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n) -
        tseq (Nn n) (E n).card) Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto
        (fun n => 2 * ((E n).card : ℝ) / Nn n * tseq (Nn n) (E n).card)
        Filter.atTop (nhds 0) := by
      have h := (h_mN.const_mul 2).mul h_t
      rw [mul_zero, zero_mul] at h
      refine h.congr fun n => by ring
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [Real.norm_eq_abs]
    exact ratio_close (hN4 n) (E n) (hE n) (ℓ n) (hℓ n)
  have h := h_t.add h_diff
  rw [add_zero] at h
  refine h.congr fun n => by ring

theorem bernoulli_ratio_limit' (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n)
    (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) (c : ℝ)
    (_hc : 0 < c)
    (hm : Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
      Filter.atTop (nhds (Real.exp (c ^ 2 / 2))) :=
  ratio_tendsto Nn hN4 hNlim E hE ℓ hℓ c hm

theorem bernoulli_ratio_tendsto_one_iff' (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n)
    (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
        Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds 0) := by
  have hNr : Filter.Tendsto (fun n => (Nn n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hNlim
  have hNpos : ∀ n, (0 : ℝ) < Nn n := fun n => by
    have := hN4 n
    exact_mod_cast (by omega : 0 < Nn n)
  constructor
  · intro hr
    -- `m^2 / N ≤ 9 (r - 1) + 1 / N`
    have hbound : ∀ n, ((E n).card : ℝ) ^ 2 / Nn n ≤
        9 * (gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n) - 1) + 1 / (Nn n : ℝ) := by
      intro n
      have hd := (bernoulli_domination' (hN4 n) (E n) (hE n) (ℓ n) (hℓ n)).2
      rw [Nat.cast_choose_two] at hd
      have hn : (4 : ℝ) ≤ Nn n := by exact_mod_cast hN4 n
      have hm0 : (0 : ℝ) ≤ (E n).card := Nat.cast_nonneg _
      generalize gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n) = r at hd ⊢
      have hmm : ((E n).card : ℝ) ^ 2 ≤ 2 * (((E n).card : ℝ) * (((E n).card : ℝ) - 1)) + 1 := by
        rcases Nat.lt_or_ge (E n).card 2 with h | h
        · interval_cases (E n).card <;> norm_num
        · have : (2 : ℝ) ≤ (E n).card := by exact_mod_cast h
          nlinarith
      have hmm0 : 0 ≤ ((E n).card : ℝ) * (((E n).card : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos (E n).card with h | h
        · rw [h]; simp
        · have : (1 : ℝ) ≤ (E n).card := by exact_mod_cast h
          exact mul_nonneg hm0 (by linarith)
      generalize ((E n).card : ℝ) = m at hd hm0 hmm hmm0 ⊢
      generalize (Nn n : ℝ) = N at hd hn ⊢
      have hN0 : 0 < N := by linarith
      have hN1 : 0 < N - 1 := by linarith
      have hfrac : 4 / 9 / N ≤ (N - 2) ^ 2 / (N - 1) ^ 3 := by
        rw [div_le_div_iff₀ hN0 (by positivity)]
        have h4 : 0 ≤ N - 4 := by linarith
        have : 9 * N * (N - 2) ^ 2 - 4 * (N - 1) ^ 3 =
            5 * (N - 4) ^ 3 + 36 * (N - 4) ^ 2 + 72 * (N - 4) + 36 := by ring
        have h5 : 0 ≤ 5 * (N - 4) ^ 3 + 36 * (N - 4) ^ 2 + 72 * (N - 4) + 36 := by positivity
        linarith
      have h6 : m * (m - 1) / 2 * (4 / 9 / N) ≤
          m * (m - 1) / 2 * ((N - 2) ^ 2 / (N - 1) ^ 3) :=
        mul_le_mul_of_nonneg_left hfrac (div_nonneg hmm0 (by norm_num))
      have e0 : m * (m - 1) / 2 * (N - 2) ^ 2 / (N - 1) ^ 3 =
          m * (m - 1) / 2 * ((N - 2) ^ 2 / (N - 1) ^ 3) := by ring
      have h7 : m * (m - 1) / N ≤ 9 / 2 * (r - 1) := by
        have e : m * (m - 1) / 2 * (4 / 9 / N) = 2 / 9 * (m * (m - 1) / N) := by
          field_simp
          ring
        rw [e] at h6
        linarith
      have h8 : m ^ 2 / N ≤ (2 * (m * (m - 1)) + 1) / N :=
        div_le_div_of_nonneg_right hmm hN0.le
      have e2 : (2 * (m * (m - 1)) + 1) / N = 2 * (m * (m - 1) / N) + 1 / N := by
        field_simp
      linarith
    have h_inv : Filter.Tendsto (fun n => 1 / (Nn n : ℝ)) Filter.atTop (nhds 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hNr
    have hub : Filter.Tendsto (fun n =>
        9 * (gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n) - 1) + 1 / (Nn n : ℝ))
        Filter.atTop (nhds 0) := by
      have h := ((hr.sub_const 1).const_mul 9).add h_inv
      simpa using h
    have hsqz : Filter.Tendsto (fun n => ((E n).card : ℝ) ^ 2 / Nn n) Filter.atTop (nhds 0) :=
      squeeze_zero (fun n => div_nonneg (sq_nonneg _) (hNpos n).le) hbound hub
    have h := (Real.continuous_sqrt.tendsto 0).comp hsqz
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  · intro hm
    have h := ratio_tendsto Nn hN4 hNlim E hE ℓ hℓ 0 hm
    simpa using h

end CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026
open Finset

theorem solution (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n) (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) (c : ℝ) (hc : 0 < c)
    (hm : Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
      Filter.atTop (nhds (Real.exp (c ^ 2 / 2))) :=
  Thm.bernoulli_ratio_limit' Nn hN4 hNlim E hE ℓ hℓ c hc hm
