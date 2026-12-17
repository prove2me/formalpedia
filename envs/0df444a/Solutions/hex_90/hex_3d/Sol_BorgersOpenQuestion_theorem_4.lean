-- Prove2me | solution 1 for BorgersOpenQuestion.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:39:40.388479+00:00
-- url     : https://prove2.me/submissions/9f022517-b83b-413d-b4f0-e079d51d5c50

import Theorems.hex_48.hex_28.Thm_BorgersOpenQuestion_claim_ud_inf_largest
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

open BorgersOpenQuestion
universe w
section
variable {Z : Type w} [Fintype Z] [DecidableEq Z]

private noncomputable def mix (x y : Lottery Z) : Lottery Z :=
  ⟨fun j => (x.val j + y.val j)/2, fun j => by have := x.property.1 j; have := y.property.1 j; positivity,
    by change (∑ j, (x.val j + y.val j)/2) = 1
       rw [← Finset.sum_div, Finset.sum_add_distrib, x.property.2, y.property.2]; norm_num⟩

private def score (v : Z → ℝ) (a b c r s : Z) :=
  if (r = a ∨ r = b) ∧ (s = a ∨ s = c) then
    2*v a + (if r = a then v a else v c) + (if s = a then v a else v b)
  else 2*v r + 2*v s

private noncomputable def cell (a b c r s : Z) : Lottery Z :=
  if (r = a ∨ r = b) ∧ (s = a ∨ s = c) then
    mix (dirac a) (mix (dirac (if r = a then a else c)) (dirac (if s = a then a else b)))
  else mix (dirac r) (dirac s)

private lemma euMix (v : Z → ℝ) (x y : Lottery Z) :
    expectedUtility v (mix x y) = (expectedUtility v x + expectedUtility v y)/2 := by
  change (∑ j, ((x.val j + y.val j)/2) * v j) = _
  simp only [div_mul_eq_mul_div,add_mul, ← Finset.sum_div, Finset.sum_add_distrib,expectedUtility]
  rfl

private lemma euPure (v : Z → ℝ) (z : Z) : expectedUtility v (dirac z) = v z := by
  classical
  simp [expectedUtility, dirac, Pi.single_apply, ite_mul]

private lemma value (v : Z → ℝ) (a b c r s : Z) :
    expectedUtility v (cell a b c r s) = score v a b c r s / 4 := by
  unfold cell score
  split_ifs <;> simp_all [euMix,euPure] <;> ring

private lemma transposeScore (v : Z → ℝ) (a b c r s : Z) :
    score v a b c r s = score v a c b s r := by
  unfold score
  by_cases h : r = a ∨ r = b <;> by_cases k : s = a ∨ s = c <;> simp [h,k] <;> ring

private def Allowed (L : List Z) (x : Z) := L = [] ∨ x ∈ L

private def Cut (v : Z → ℝ) (a b c : Z) (rows cols next : List Z) :=
  ∀ x, Allowed rows x → ¬ Allowed next x → ∃ d, ∀ y, Allowed cols y →
    score v a b c x y < score v a b c d y


private lemma special1 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ b → v x < v b) (sec : ∀ x, x ≠ a → x ≠ b → v x < v a) : Cut v a b c [] [] [a, b] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxb : x = b
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxc : x = c
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm])), (sec y (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
  refine ⟨a, ?_⟩
  intro y hy
  by_cases hya : y = a
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (sec x (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
  by_cases hyb : y = b
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (sec x (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
  by_cases hyc : y = c
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (sec x (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (sec x (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm])), (sec y (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
private lemma special2 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ b → v x < v b) (sec : ∀ x, x ≠ a → x ≠ b → v x < v a) : Cut v a b c [a, b] [a, c] [a] := by
  intro x hx hn
  simp [Allowed] at hx
  rcases hx with h | h
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    simp [Allowed] at hy
    rcases hy with h | h
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (sec c (by solve_by_elim [Ne.symm]) (by solve_by_elim [Ne.symm]))]
private lemma topA1 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ a → v x < v a) (pair : v c < v b) : Cut v a b c [] [] [a] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxb : x = b
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  by_cases hxc : x = c
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  refine ⟨a, ?_⟩
  intro y hy
  by_cases hya : y = a
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyb : y = b
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyc : y = c
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
private lemma topA2 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ a → v x < v a) (pair : v b < v c) : Cut v a b c [] [a] [a] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxb : x = b
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    simp [Allowed] at hy
    subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  by_cases hxc : x = c
  · subst x
    refine ⟨a, ?_⟩
    intro y hy
    simp [Allowed] at hy
    subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  refine ⟨a, ?_⟩
  intro y hy
  simp [Allowed] at hy
  subst y
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
private lemma topC1 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ c → v x < v c)  : Cut v a b c [] [] [c] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    refine ⟨c, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  by_cases hxb : x = b
  · subst x
    refine ⟨c, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  by_cases hxc : x = c
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  refine ⟨c, ?_⟩
  intro y hy
  by_cases hya : y = a
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyb : y = b
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyc : y = c
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
private lemma topB2 (v : Z → ℝ) (a b c : Z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (best : ∀ x, x ≠ b → v x < v b)  : Cut v a b c [] [b] [b] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    refine ⟨b, ?_⟩
    intro y hy
    simp [Allowed] at hy
    subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  by_cases hxb : x = b
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxc : x = c
  · subst x
    refine ⟨b, ?_⟩
    intro y hy
    simp [Allowed] at hy
    subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  refine ⟨b, ?_⟩
  intro y hy
  simp [Allowed] at hy
  subst y
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
private lemma extra1 (v : Z → ℝ) (a b c t : Z) (ab : a ≠ b) (ac : a ≠ c) (at' : a ≠ t) (bc : b ≠ c) (bt : b ≠ t) (ct : c ≠ t)
    (best : ∀ x, x ≠ t → v x < v t) (pair : v b < v c) : Cut v a b c [] [] [a, t] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxb : x = b
  · subst x
    refine ⟨t, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyt : y = t
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  by_cases hxc : x = c
  · subst x
    refine ⟨t, ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyb : y = b
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyc : y = c
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    by_cases hyt : y = t
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
  by_cases hxt : x = t
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  refine ⟨t, ?_⟩
  intro y hy
  by_cases hya : y = a
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyb : y = b
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyc : y = c
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  by_cases hyt : y = t
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm])), (best y (by solve_by_elim [Ne.symm]))]
private lemma extra2 (v : Z → ℝ) (a b c t : Z) (ab : a ≠ b) (ac : a ≠ c) (at' : a ≠ t) (bc : b ≠ c) (bt : b ≠ t) (ct : c ≠ t)
    (best : ∀ x, x ≠ t → v x < v t) (pair : v c < v b) : Cut v a b c [] [a, t] [a, t] := by
  intro x hx hn
  by_cases hxa : x = a
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  by_cases hxb : x = b
  · subst x
    refine ⟨t, ?_⟩
    intro y hy
    simp [Allowed] at hy
    rcases hy with h | h
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  by_cases hxc : x = c
  · subst x
    refine ⟨t, ?_⟩
    intro y hy
    simp [Allowed] at hy
    rcases hy with h | h
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  by_cases hxt : x = t
  · subst x
    exact False.elim (hn (by simp [Allowed]))
  refine ⟨t, ?_⟩
  intro y hy
  simp [Allowed] at hy
  rcases hy with h | h
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
  · subst y
    simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm])), (best x (by solve_by_elim [Ne.symm]))]
private lemma extra3 (v : Z → ℝ) (a b c t : Z) (ab : a ≠ b) (ac : a ≠ c) (at' : a ≠ t) (bc : b ≠ c) (bt : b ≠ t) (ct : c ≠ t)
    (best : ∀ x, x ≠ t → v x < v t)  : Cut v a b c [a, t] [a, t] [t] := by
  intro x hx hn
  simp [Allowed] at hx
  rcases hx with h | h
  · subst x
    refine ⟨t, ?_⟩
    intro y hy
    simp [Allowed] at hy
    rcases hy with h | h
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
    · subst y
      simp [score, *, Ne.symm ab, Ne.symm ac, Ne.symm bc, Ne.symm at', Ne.symm bt, Ne.symm ct] <;> linarith [(best a (by solve_by_elim [Ne.symm])), (best b (by solve_by_elim [Ne.symm])), (best c (by solve_by_elim [Ne.symm]))]
  · subst x
    exact False.elim (hn (by simp [Allowed]))

private def Bound (R : Set Z) (l : List Z) := ∀ x ∈ R, Allowed l x

private def Closed (v : Z → ℝ) (a b c : Z) (R C : Set Z) :=
  ∀ {l m n}, Bound R l → Bound C m → Cut v a b c l m n → Bound R n

private lemma freeB (R : Set Z) : Bound R [] := fun _ _ => Or.inl rfl

private lemma specialBounds {a b c : Z} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {v w : Z → ℝ} {R C : Set Z}
    (r : Closed v a b c R C) (s : Closed w a c b C R)
    (hb : ∀ x, x ≠ b → v x < v b) (hc : ∀ x, x ≠ c → w x < w c)
    (ha : ∀ x, x ≠ a → x ≠ b → v x < v a) (ha' : ∀ x, x ≠ a → x ≠ c → w x < w a) :
    Bound R [a] ∧ Bound C [a] := by
  have hr := r (freeB _) (freeB _) (special1 v a b c ab ac bc hb ha)
  have hs := s (freeB _) (freeB _) (special1 w a c b ac ab bc.symm hc ha')
  exact ⟨r hr hs (special2 _ _ _ _ ab ac bc hb ha), s hs hr (special2 _ _ _ _ ac ab bc.symm hc ha')⟩

private lemma sameBounds {a b c t : Z} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {v w : Z → ℝ} {R C : Set Z}
    (r : Closed v a b c R C) (s : Closed w a c b C R)
    (hv : ∀ x, x ≠ t → v x < v t) (hw : ∀ x, x ≠ t → w x < w t)
    (ord : v c < v b) (ord' : w c < w b) :
    Bound R [t] ∧ Bound C [t] := by
  by_cases ta : t = a
  · subst t
    have hr := r (freeB _) (freeB _) (topA1 _ _ _ _ ab ac bc hv ord)
    exact ⟨hr, s (freeB _) hr (topA2 _ _ _ _ ac ab bc.symm hw ord')⟩
  by_cases tb : t = b
  · subst t
    have hs := s (freeB _) (freeB _) (topC1 _ _ _ _ ac ab bc.symm hw)
    exact ⟨r (freeB _) hs (topB2 _ _ _ _ ab ac bc hv), hs⟩
  by_cases tc : t = c
  · subst t
    have hr := r (freeB _) (freeB _) (topC1 _ _ _ _ ab ac bc hv)
    exact ⟨hr, s (freeB _) hr (topB2 _ _ _ _ ac ab bc.symm hw)⟩
  have hs := s (freeB _) (freeB _) (extra1 _ _ _ _ _ ac ab (Ne.symm ta) bc.symm (Ne.symm tc) (Ne.symm tb) hw ord')
  have hr := r (freeB _) hs (extra2 _ _ _ _ _ ab ac (Ne.symm ta) bc (Ne.symm tb) (Ne.symm tc) hv ord)
  exact ⟨r hr hs (extra3 _ _ _ _ _ ab ac (Ne.symm ta) bc (Ne.symm tb) (Ne.symm tc) hv),
    s hs hr (extra3 _ _ _ _ _ ac ab (Ne.symm ta) bc.symm (Ne.symm tc) (Ne.symm tb) hw)⟩

private lemma mixSame (y : Lottery Z) : mix y y = y := by
  ext j
  change (y.val j + y.val j)/2 = y.val j
  ring

private lemma diagonal {a b c : Z} (bc : b ≠ c) (t : Z) : cell a b c t t = dirac t := by
  by_cases h : t = a
  · subst t; simp [cell,mixSame]
  · simp [cell,h, show ¬ (t = b ∧ t = c) from fun k => bc (k.1.symm.trans k.2),mixSame]

private lemma noGain {v : Z → ℝ} {a b c : Z} (bc : b ≠ c) (h : v c < v a) (h' : ∀ x, x ≠ a → x ≠ b → v x < v a)
    (x : Z) : expectedUtility v (cell a b c x a) ≤ v a := by
  rw [value]
  by_cases hx : x = a
  · subst x; simp [score]; linarith
  by_cases hy : x = b
  · subst x; simp [score, hx] <;> linarith
  · simp [score, hx, hy]; linarith [h' x hx hy]

private lemma commonGain {v : Z → ℝ} {t : Z} (ht : ∀ x, x ≠ t → v x < v t) (y : Lottery Z) :
    expectedUtility v y ≤ v t := by
  have h (x : Z) : v x ≤ v t := by by_cases hx : x = t; simp [hx]; exact (ht x hx).le
  calc
    _ ≤ ∑ x, y.val x * v t := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (y.property.1 x)
    _ = _ := by rw [← Finset.sum_mul, y.property.2, one_mul]

end

section
variable {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

private lemma closedAt (g : (I → Z) → Lottery Z) (v : I → Z → ℝ) (i j : I) (hji : j ≠ i) (a b c : Z)
    (T : I → Set Z) (nd : HasNonDominationProperty g v T)
    (formula : ∀ s d, expectedUtility (v i) (g (Function.update s i d)) = score (v i) a b c d (s j)/4) :
    Closed (v i) a b c (T i) (T j) := by
  intro l m n hr hc cut x hx
  by_contra he
  obtain ⟨d,hd⟩ := cut x (hr x hx) he
  apply nd i x hx
  refine ⟨d, ?_⟩
  intro s hs
  rw [formula,formula]
  exact div_lt_div_of_pos_right (hd (s j) (hc _ (hs j hji))) (by norm_num)

private lemma secondTop {θ : I → Z → Z → Prop} (strict : θ ∈ strictDomain I Z)
    (i : I) (a : Z) (hc : {x | θ i a x}.ncard = Nat.card Z - 1) :
    ∃ b : Z, a ≠ b ∧ ∀ x, (¬ θ i a x) ↔ x = b := by
  let L := {x | θ i a x}
  have pos : 0 < Nat.card Z := by letI : Nonempty Z := ⟨a⟩; exact Nat.card_pos
  have card := Set.ncard_compl L
  change L.ncard = _ at hc
  have one : Lᶜ.ncard = 1 := by omega
  obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp one
  have iff (x : Z) : (¬ θ i a x) ↔ x = b := by
    change x ∈ Lᶜ ↔ _
    rw [hb]; rfl
  refine ⟨b, fun h => ?_, iff⟩
  exact (iff a |>.mpr h) (or_self_iff.mp ((strict.1 i).1 a a))

private lemma ranked {θ : I → Z → Z → Prop} {v : I → Z → ℝ} (rep : IsCardinalRep θ v)
    (strict : θ ∈ strictDomain I Z) (i : I) (a b : Z) (ab : a ≠ b)
    (iff : ∀ x, (¬ θ i a x) ↔ x = b) :
    (∀ x, x ≠ b → v i x < v i b) ∧ (∀ x, x ≠ a → x ≠ b → v i x < v i a) := by
  have above : v i a < v i b := lt_of_not_ge fun h => (iff b |>.mpr rfl) ((rep _ _ _).mpr h)
  have below (x : Z) (hx : x ≠ b) : θ i a x := by by_contra no; exact hx ((iff x).mp no)
  exact ⟨fun x hx => lt_of_le_of_lt ((rep _ _ _).mp (below x hx)) above,
    fun x ha hb => lt_of_not_ge fun h => ha (strict.2 _ _ i ((rep _ _ _).mpr h) (below x hb))⟩
end

theorem solution {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (θbar : I → Z → Z → Prop) (hθbar : θbar ∈ strictDomain I Z)
    (f : (I → Z → Z → Prop) → Z)
    (hf : ∀ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ (i : I) (z : Z), θ i (f θ) z)
    (hpair : ∃ i1 i2 : I, i1 ≠ i2 ∧ θbar ∈ ThetaPair i1 i2 (f θbar)) :
    ∃ (S : I → Type w) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
      UDInfImplements ({θbar} ∪ (unaDomain I Z ∩ strictDomain I Z))
        (repUnion ({θbar} ∪ (unaDomain I Z ∩ strictDomain I Z))) f g := by
  classical
  obtain ⟨i,j,hij,hp⟩ := hpair
  let a := f θbar
  obtain ⟨b,ab,hb⟩ := secondTop hθbar i a hp.2.1
  obtain ⟨c,ac,hc⟩ := secondTop hθbar j a hp.2.2.1
  have bc : b ≠ c := by
    rintro rfl
    apply hp.2.2.2
    ext x
    exact not_iff_not.mp ((hb x).trans (hc x).symm)
  let g (s : I → Z) := cell a b c (s i) (s j)
  refine ⟨fun _ => Z, fun _ => inferInstance, g, ?_⟩
  intro θ hθ v hv
  let T := fun k => ⋂ n : ℕ, udk g v (n+1) k
  haveI : Nontrivial I := ⟨⟨i,j,hij⟩⟩
  haveI : Nontrivial Z := ⟨⟨a,b,ab⟩⟩
  have nd : HasNonDominationProperty g v T :=
    (claim_ud_inf_largest (Nat.succ_le_of_lt Fintype.one_lt_card) (Nat.succ_le_of_lt Fintype.one_lt_card)
      (fun _ => inferInstance) g v).1
  have row : Closed (v i) a b c (T i) (T j) := closedAt g v i j hij.symm a b c T nd (fun s d => by simp [g,Function.update_of_ne hij.symm,value])
  have col : Closed (v j) a c b (T j) (T i) := closedAt g v j i hij a c b T nd (fun s d => by
    simp only [g,Function.update_self,Function.update_of_ne hij,value]
    rw [transposeScore])
  let t := f θ
  let q : I → Z := fun _ => t
  have diag : g q = dirac t := diagonal bc t
  suffices H : (Bound (T i) [t] ∧ Bound (T j) [t]) ∧
      (∀ k x, expectedUtility (v k) (g (Function.update q k x)) ≤ v k t) by
    have keep (n : ℕ) : ∀ k, t ∈ udk g v n k := by
      induction n with
      | zero => exact fun _ => trivial
      | succ n ih =>
        intro k
        refine ⟨ih k, ?_⟩
        rintro ⟨x,hx⟩
        have E := hx q (fun l _ => ih l)
        have eq : Function.update q k t = q := Function.update_eq_self k q
        rw [eq,diag,euPure] at E
        exact E.not_ge (H.2 k x)
    apply Set.Subset.antisymm
    · rintro y ⟨s,hs,rfl⟩
      have hi : s i = t := by simpa [Allowed] using H.1.1 _ (hs i trivial)
      have hj : s j = t := by simpa [Allowed] using H.1.2 _ (hs j trivial)
      change cell a b c (s i) (s j) = dirac t
      rw [hi,hj,diagonal bc]
    · exact Set.singleton_subset_iff.mpr ⟨q,fun k _ => Set.mem_iInter.mpr fun n => keep (n+1) k,diag⟩
  rcases hθ with he | huna
  · have eq : θ = θbar := he
    subst θ
    obtain ⟨topb,secb⟩ := ranked hv.2 hθbar i a b ab hb
    obtain ⟨topc,secc⟩ := ranked hv.2 hθbar j a c ac hc
    refine ⟨specialBounds ab ac bc row col topb topc secb secc, ?_⟩
    intro k x
    by_cases hk : k = i
    · subst k
      simpa [g,q,t,a,Function.update_of_ne hij.symm] using
        noGain bc (secb c ac.symm bc.symm) secb x
    by_cases hk' : k = j
    · subst k
      have E := noGain bc.symm (secc b ab.symm bc) secc x
      rw [value, transposeScore] at E
      simpa [g,q,t,a,Function.update_of_ne hij,value] using E
    · simp [g,Function.update_of_ne (Ne.symm hk),Function.update_of_ne (Ne.symm hk'),q,diagonal bc,euPure]
  · have ht (k : I) (x : Z) (hx : x ≠ t) : v k x < v k t := by
      exact lt_of_not_ge fun le => hx (huna.2.2 _ _ k ((hv.2 _ _ _).mpr le) (hf θ huna k x))
    refine ⟨?_,fun k x => commonGain (ht k) _⟩
    have transfer (x y : Z) (h : v i x < v i y) : v j x < v j y := by
      apply lt_of_not_ge
      intro H
      exact h.not_ge ((hv.2 _ _ _).mp ((huna.1.2 x y i j).mpr ((hv.2 _ _ _).mpr H)))
    rcases lt_trichotomy (v i c) (v i b) with h | h | h
    · exact sameBounds ab ac bc row col (ht i) (ht j) h (transfer c b h)
    · exact False.elim (bc (huna.2.2 _ _ i ((hv.2 _ _ _).mpr h.le) ((hv.2 _ _ _).mpr h.ge)))
    · exact (sameBounds ac ab bc.symm col row (ht j) (ht i) (transfer b c h) h).symm
