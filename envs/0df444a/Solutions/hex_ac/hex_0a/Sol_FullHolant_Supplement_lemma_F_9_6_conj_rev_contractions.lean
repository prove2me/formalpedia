-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_6_conj_rev_contractions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:12.636721+00:00
-- url     : https://prove2.me/submissions/a188c181-6dfc-4999-a9a0-46f7a875df45

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Basic

theorem solution {n : ℕ} (G : (Fin n → Bool) → ℂ) (contr : ((Fin n → Bool) → ℂ) → Fin n → Fin n → (Fin n → Bool) → ℂ)
    (hcontr : ∀ (H : (Fin n → Bool) → ℂ) (i j : Fin n) (x : Fin n → Bool),
      contr H i j x = H (Function.update (Function.update x i false) j true) +
        H (Function.update (Function.update x i true) j false)) :
    (∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => (starRingEnd ℂ) (G y)) i j x = (starRingEnd ℂ) (contr G i j x)) ∧
    (∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => G (fun k => !y k)) i j x = contr G i j (fun k => !x k)) ∧
    (∀ (i j : Fin n), i ≠ j →
      (∀ x, (starRingEnd ℂ) (contr G i j x) = contr G i j x) →
      (∀ x, contr G i j (fun k => !x k) = contr G i j x) →
      (∀ x, contr (fun y => G y - (starRingEnd ℂ) (G y)) i j x = 0) ∧
      (∀ x, contr (fun y => G y - G (fun k => !y k)) i j x = 0)) := by
  have hconj : ∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => (starRingEnd ℂ) (G y)) i j x = (starRingEnd ℂ) (contr G i j x) := by
    intro i j _ x; rw [hcontr, hcontr, map_add]
  have upd : ∀ (x : Fin n → Bool) (i j : Fin n) (a b : Bool), i ≠ j →
      (fun k => !(Function.update (Function.update x i a) j b) k) =
        Function.update (Function.update (fun k => !x k) i (!a)) j (!b) := by
    intro x i j a b hij
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hkj]
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hrev : ∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => G (fun k => !y k)) i j x = contr G i j (fun k => !x k) := by
    intro i j hij x
    rw [hcontr, hcontr]
    rw [upd x i j false true hij, upd x i j true false hij]
    simp only [Bool.not_false, Bool.not_true]
    ring
  refine ⟨hconj, hrev, ?_⟩
  intro i j hij hreal hsym
  constructor
  · intro x
    have e : contr (fun y => G y - (starRingEnd ℂ) (G y)) i j x =
        contr G i j x - contr (fun y => (starRingEnd ℂ) (G y)) i j x := by
      rw [hcontr, hcontr, hcontr]; ring
    rw [e, hconj i j hij, hreal, sub_self]
  · intro x
    have e : contr (fun y => G y - G (fun k => !y k)) i j x =
        contr G i j x - contr (fun y => G (fun k => !y k)) i j x := by
      rw [hcontr, hcontr, hcontr]; ring
    rw [e, hrev i j hij, hsym, sub_self]
