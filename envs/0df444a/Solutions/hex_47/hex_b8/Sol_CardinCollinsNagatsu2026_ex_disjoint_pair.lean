-- Prove2me | solution 1 for CardinCollinsNagatsu2026.ex_disjoint_pair
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:47:52.862252+00:00
-- url     : https://prove2.me/submissions/86a7aeb3-ffea-47cb-8473-688dcd7d60d3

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

abbrev emb {M N : ℕ} (h : M ≤ N) (p : Fin M × Fin M) : Fin N × Fin N :=
  (Fin.castLE h p.1, Fin.castLE h p.2)

lemma emb_injective {M N : ℕ} (h : M ≤ N) : Function.Injective (emb (N := N) h) := by
  intro p q hpq
  simp only [emb, Prod.mk.injEq] at hpq
  exact Prod.ext (Fin.castLE_injective h hpq.1) (Fin.castLE_injective h hpq.2)

instance decIsMatching {M : ℕ} (E : Finset (Fin M × Fin M)) : Decidable (IsMatching E) :=
  inferInstanceAs (Decidable (∀ e ∈ E, ∀ e' ∈ E, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'))

lemma isMatching_image {M N : ℕ} (h : M ≤ N) (S : Finset (Fin M × Fin M)) :
    IsMatching (S.image (emb (N := N) h)) ↔ IsMatching S := by
  constructor
  · intro H e he e' he' hh
    apply emb_injective h
    apply H _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ he')
    rcases hh with hh | hh
    · left; simp [hh]
    · right; simp [hh]
  · intro H e he e' he' hh
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he'
    congr 1
    apply H a ha b hb
    rcases hh with hh | hh
    · left; exact Fin.castLE_injective h hh
    · right; exact Fin.castLE_injective h hh

lemma matchProb_image {M N : ℕ} (h : M ≤ N) (S : Finset (Fin M × Fin M)) :
    matchProb N (S.image (emb h)) =
      if IsMatching S then 1 / (N.descFactorial S.card : ℝ) else 0 := by
  by_cases hS : IsMatching S
  · rw [if_pos hS, matchProb_of_matching ((isMatching_image h S).mpr hS),
      card_image_of_injective _ (emb_injective h)]
  · rw [if_neg hS, matchProb_of_not_matching (fun H => hS ((isMatching_image h S).mp H))]

lemma cast_desc_two {N : ℕ} (hN : 2 ≤ N) : (N.descFactorial 2 : ℝ) = N * (N - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
  ring

lemma cast_desc_three {N : ℕ} (hN : 3 ≤ N) :
    (N.descFactorial 3 : ℝ) = N * (N - 1) * (N - 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ, Nat.cast_mul,
    cast_desc_two (by omega)]
  push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
  ring

lemma cast_desc_four {N : ℕ} (hN : 4 ≤ N) :
    (N.descFactorial 4 : ℝ) = N * (N - 1) * (N - 2) * (N - 3) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ, Nat.cast_mul,
    cast_desc_three (by omega)]
  push_cast [Nat.cast_sub (by omega : 3 ≤ N)]
  ring

theorem ex_disjoint_pair' {N : ℕ} (hN : 4 ≤ N) :
    permExp N (fun g =>
      centered N (monomial (({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g *
      centered N (monomial (({(2, 2), (3, 3)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g) =
      2 * (2 * (N : ℝ) - 3) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2) := by
  rw [two_blocks', ← Finset.image_union]
  have e1 := matchProb_image hN ({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4))
  have e2 := matchProb_image hN ({(2, 2), (3, 3)} : Finset (Fin 4 × Fin 4))
  have e3 := matchProb_image hN
    (({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4)) ∪ {(2, 2), (3, 3)})
  rw [if_pos (by decide), show Finset.card _ = 2 from by decide] at e1 e2
  rw [if_pos (by decide), show Finset.card _ = 4 from by decide] at e3
  delta emb at e1 e2 e3
  rw [e1, e2, e3, cast_desc_two (by omega : 2 ≤ N), cast_desc_four hN]
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hne : (N : ℝ) ≠ 0 := by linarith
  have hne1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hne3 : (N : ℝ) - 3 ≠ 0 := by linarith
  field_simp
  ring

end CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026
open Finset

theorem solution {N : ℕ} (hN : 4 ≤ N) :
    permExp N (fun g =>
      centered N (monomial (({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g *
      centered N (monomial (({(2, 2), (3, 3)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g) =
      2 * (2 * (N : ℝ) - 3) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2) :=
  Thm.ex_disjoint_pair' hN
