-- Prove2me | solution 1 for HADA.accuracy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:09.787199+00:00
-- url     : https://prove2.me/submissions/a4344589-b7bd-406b-8772-7ba796fabd6a

import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty
import Theorems.hex_e8.hex_a4.Thm_HADA_Proc_run_valid
import Theorems.hex_4f.hex_71.Thm_HADA_Proc_run_resp
import Theorems.hex_7c.hex_3a.Thm_HADA_Proc_run_law
import Theorems.hex_f5.hex_2c.Thm_HierADA_lemma_3_3
import Theorems.hex_6f.hex_97.Thm_HierADA_lemma_3_6
set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section basics
variable {k p b : ℕ}
lemma acc_step_ans_prefix (st : St) (x : (Fin k ⊕ (Fin p × Fin b)) × ℤ) :
    st.ans <+: (St.step st x).ans := by
  rcases x with ⟨c | c, r⟩
  · exact List.prefix_append _ _
  · simp only [St.step]
    split_ifs <;> exact List.prefix_refl _
lemma acc_foldl_ans_prefix (l : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (st : St) :
    st.ans <+: (l.foldl St.step st).ans := by
  induction l generalizing st with
  | nil => exact List.prefix_refl _
  | cons x l ih => exact (acc_step_ans_prefix st x).trans (ih _)
lemma acc_fold_take_succ (T : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (i : ℕ) (hi : i < T.length) :
    fold (T.take (i + 1)) = St.step (fold (T.take i)) (T[i]'hi) := by
  unfold fold
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl
lemma acc_ans_prefix (T : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (i : ℕ) :
    (fold (T.take i)).ans <+: (fold T).ans := by
  have : fold T = (T.drop i).foldl St.step (fold (T.take i)) := by
    unfold fold
    rw [← List.foldl_append, List.take_append_drop]
  rw [this]; exact acc_foldl_ans_prefix _ _
lemma acc_ans_take (T : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (i : ℕ) :
    (fold (T.take i)).ans = (fold T).ans.take (fold (T.take i)).ans.length := by
  obtain ⟨l, hl⟩ := acc_ans_prefix T i
  rw [← hl]; simp
lemma acc_step_inl (st : St) (t : Fin k) (r : ℤ) :
    St.step (p := p) (b := b) st (Sum.inl t, r) =
      { st with e := 0, sg := false, ans := st.ans ++ [r] } := rfl
lemma acc_step_inr_one (st : St) (c : Fin p × Fin b) :
    St.step (k := k) st (Sum.inr c, 1) =
      { st with corr := st.corr ++ [(st.e, if st.sg then -1 else 1, st.ans.length)],
                T := Function.update st.T st.e (st.T st.e + 1), e := 0, sg := false } := by
  simp [St.step]
lemma acc_step_inr_ne (st : St) (c : Fin p × Fin b) (r : ℤ) (hr : r ≠ 1) :
    St.step (k := k) st (Sum.inr c, r) =
      if st.sg then { st with e := st.e + 1, sg := false } else { st with sg := true } := by
  simp [St.step, hr]
end basics
section phi
open HierADA
lemma acc_regW (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) :
    regWeights τ r G ∈ NondualOpt.cappedSimplex r 8 ∧
    ∀ v ∈ NondualOpt.cappedSimplex r 8, objective τ r G v ≤ objective τ r G (regWeights τ r G) := by
  obtain ⟨c, -, hmem, hmax, heq⟩ := (lemma_3_6 τ hτ r hr).1 G
  rw [heq]; exact ⟨hmem, hmax⟩
lemma acc_Phi_eq (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) :
    Phi τ r G = objective τ r G (regWeights τ r G) := by
  obtain ⟨hmem, hmax⟩ := acc_regW τ hτ r hr G
  unfold Phi
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, hmem, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; exact hmax v hv
lemma acc_Phi_ge (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) (G u : Fin r → ℝ)
    (hu : u ∈ NondualOpt.cappedSimplex r 8) : objective τ r G u ≤ Phi τ r G := by
  rw [acc_Phi_eq τ hτ r hr]; exact (acc_regW τ hτ r hr G).2 u hu
lemma acc_penalty_nonneg (r : ℕ) (w : Fin r → ℝ) : 0 ≤ penalty r w := by
  unfold penalty
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ => sq_nonneg _
lemma acc_Phi_zero (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) : Phi τ r 0 ≤ 0 := by
  rw [acc_Phi_eq τ hτ r hr]
  unfold objective
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, neg_nonpos]
  exact acc_penalty_nonneg _ _
lemma acc_term_step (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) (G g u : Fin r → ℝ) :
    (Phi τ r (G + g) - objective τ r (G + g) u) - (Phi τ r G - objective τ r G u) ≤
      τ / 4 * ∑ i, (regWeights τ r G i - u i) * g i + τ ^ 2 / 32 * ‖g‖ ^ 2 := by
  have h1 := (lemma_3_3 τ hτ r hr).1 G g
  have h2 : objective τ r (G + g) u - objective τ r G u = τ / 4 * ∑ i, g i * u i := by
    unfold objective; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  have h3 : ∑ i, (regWeights τ r G i - u i) * g i =
      ∑ i, regWeights τ r G i * g i - ∑ i, g i * u i := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
  rw [h3]; nlinarith
end phi
section procLemmas
variable {X : Type}
lemma acc_next_inl (prm : Prm) (h : Hist (Comp prm)) (t : Fin prm.k)
    (hn : next prm h = some (Sum.inl t)) :
    ¬ (fold h).e + 1 < prm.p ∧ (fold h).ans.length < prm.k := by
  unfold next at hn
  simp only at hn
  split_ifs at hn with h1 h2 h3
  · simp at hn
  · exact ⟨h2, h1⟩
lemma acc_next_inr (prm : Prm) (h : Hist (Comp prm)) (c : Fin prm.p × Fin prm.Bmax)
    (hn : next prm h = some (Sum.inr c)) :
    (fold h).e + 1 < prm.p ∧ (fold h).ans.length < prm.k ∧ c.1.val = (fold h).e := by
  unfold next at hn
  simp only at hn
  split_ifs at hn with h1 h2 h3
  · simp only [Option.some.injEq, Sum.inr.injEq] at hn
    subst hn
    exact ⟨h2, h1, rfl⟩
  · simp at hn
lemma acc_next_none (prm : Prm) (h : Hist (Comp prm)) (hn : next prm h = none) :
    ¬ (fold h).ans.length < prm.k ∨ ((fold h).e + 1 < prm.p ∧
      ¬ ((fold h).T (fold h).e < prm.B (fold h).e ∧ (fold h).T (fold h).e < prm.Bmax)) := by
  unfold next at hn
  simp only at hn
  split_ifs at hn with h1 h2 h3
  · exact Or.inr ⟨h2, h3⟩
  · exact Or.inl h1
lemma acc_resp_inl (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (h : Hist (Comp prm)) (t : Fin prm.k)
    (η : Fin (prm.F + 1) → ℤ) (hp : 0 < prm.p) :
    resp prm S Q (Sum.inl t) h η =
      ⌊mu prm S Q (fold h) ⟨0, hp⟩ (Q (fold h).ans) / prm.γ⌋ + η 0 := by
  simp [resp, hp]
lemma acc_resp_inr (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (h : Hist (Comp prm)) (e : Fin prm.p) (φ : Fin prm.Bmax)
    (η : Fin (prm.F + 1) → ℤ) (he : e.val + 1 < prm.p) :
    ∃ v : ℤ, (v = 0 ∨ ∃ i, v = η i) ∧ resp prm S Q (Sum.inr (e, φ)) h η =
      if prm.τ + prm.γ * (η 0 : ℝ) ≤ (if (fold h).sg then -1 else 1) *
          (mu prm S Q (fold h) ⟨e.val + 1, he⟩ (Q (fold h).ans) -
            mu prm S Q (fold h) e (Q (fold h).ans)) + prm.γ * (v : ℝ) then 1 else 0 := by
  refine ⟨if hv : h.length + 1 < prm.F + 1 then η ⟨h.length + 1, hv⟩ else 0, ?_, ?_⟩
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · simp only [resp, he, dite_true]
lemma acc_score_corr (Q : List ℤ → StatisticalQuery X) (st : St) {k p b : ℕ}
    (c : Fin p × Fin b) (j : ℕ) (x : X) :
    score Q (St.step (k := k) st (Sum.inr c, 1)) j x = score Q st j x +
      ((if st.e = j then ((if st.sg then -1 else 1 : ℤ) : ℝ) * (Q st.ans x : ℝ) else 0) +
       (if st.e + 1 = j then -((if st.sg then -1 else 1 : ℤ) : ℝ) / 4 * (Q st.ans x : ℝ)
        else 0)) := by
  rw [acc_step_inr_one]
  simp only [score, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.take_length]
lemma acc_score_ans (Q : List ℤ → StatisticalQuery X) (st : St) {k p b : ℕ}
    (t : Fin k) (r : ℤ) (hc : ∀ c ∈ st.corr, c.2.2 ≤ st.ans.length) (j : ℕ) (x : X) :
    score Q (St.step (p := p) (b := b) st (Sum.inl t, r)) j x = score Q st j x := by
  rw [acc_step_inl]
  simp only [score]
  congr 1
  apply List.map_congr_left
  intro c hcm
  rw [List.take_append_of_le_length (hc c hcm)]
lemma acc_score_fail (Q : List ℤ → StatisticalQuery X) (st : St) {k p b : ℕ}
    (c : Fin p × Fin b) (r : ℤ) (hr : r ≠ 1) (j : ℕ) (x : X) :
    score Q (St.step (k := k) st (Sum.inr c, r)) j x = score Q st j x := by
  rw [acc_step_inr_ne st c r hr]
  split <;> rfl
lemma acc_mu_congr (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st st' : St)
    (h : ∀ j x, score Q st' j x = score Q st j x) (j : Fin prm.p) (f : StatisticalQuery X) :
    mu prm S Q st' j f = mu prm S Q st j f := by
  unfold mu wts
  simp only [h]
end procLemmas
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section pot
variable {X : Type} [Fintype X]
noncomputable def acc_G (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (j : Fin prm.p) : Fin (prm.n j) → ℝ :=
  fun i => score Q st j.val (S j i)
noncomputable def acc_Psi (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st : St) : ℝ :=
  ∑ j : Fin prm.p, if j.val + 1 < prm.p then (4 : ℝ) ^ j.val *
    (HierADA.Phi prm.τ (prm.n j) (acc_G prm S Q st j) -
      HierADA.objective prm.τ (prm.n j) (acc_G prm S Q st j) (u j)) else 0
noncomputable def acc_W (prm : Prm) (st : St) : ℝ :=
  ∑ e ∈ Finset.range (prm.p - 1), (4 : ℝ) ^ e * (st.T e : ℝ)
lemma acc_mu_learned (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (j : Fin prm.p) (f : StatisticalQuery X)
    (hj : j.val + 1 < prm.p) :
    mu prm S Q st j f = ∑ i, HierADA.regWeights prm.τ (prm.n j) (acc_G prm S Q st j) i *
      (f (S j i) : ℝ) := by
  unfold mu wts acc_G; rw [if_neg (by omega)]
lemma acc_mu_anchor (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (j : Fin prm.p) (f : StatisticalQuery X)
    (hj : j.val + 1 = prm.p) :
    mu prm S Q st j f = ∑ i, (1 / (prm.n j : ℝ)) * (f (S j i) : ℝ) := by
  unfold mu wts; rw [if_pos hj]
lemma acc_Psi_nonneg (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st : St)
    (hτ : 0 < prm.τ) (hn : ∀ j, 1 ≤ prm.n j)
    (hu : ∀ j : Fin prm.p, j.val + 1 < prm.p → u j ∈ NondualOpt.cappedSimplex (prm.n j) 8) :
    0 ≤ acc_Psi prm S Q u st := by
  unfold acc_Psi
  apply Finset.sum_nonneg
  intro j _
  split_ifs with hj
  · exact mul_nonneg (by positivity)
      (sub_nonneg.2 (acc_Phi_ge _ hτ _ (hn j) _ _ (hu j hj)))
  · exact le_refl _
lemma acc_Psi_corr (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st : St)
    (c : Fin prm.p × Fin prm.Bmax)
    (hτ : 0 < prm.τ) (hn : ∀ j, 1 ≤ prm.n j) (he : st.e + 1 < prm.p)
    (hu : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      |∑ i, u j i * (Q st.ans (S j i) : ℝ) - populationMean P (Q st.ans)| ≤ prm.τ / 64)
    (hanc : ∀ j : Fin prm.p, j.val + 1 = prm.p →
      |mu prm S Q st j (Q st.ans) - populationMean P (Q st.ans)| ≤ prm.τ / 32)
    (htrig : 31 * prm.τ / 32 ≤ ((if st.sg then -1 else 1 : ℤ) : ℝ) *
      (mu prm S Q st ⟨st.e + 1, he⟩ (Q st.ans) - mu prm S Q st ⟨st.e, by omega⟩ (Q st.ans))) :
    acc_Psi prm S Q u (St.step st ((Sum.inr c, 1) : Comp prm × ℤ)) ≤
      acc_Psi prm S Q u st - (4 : ℝ) ^ st.e * prm.τ ^ 2 / 16 := by
  set q : ℝ := ((if st.sg then -1 else 1 : ℤ) : ℝ) with hqdef
  have hq : q = 1 ∨ q = -1 := by rw [hqdef]; split <;> simp
  set f := Q st.ans with hf
  set st' := St.step st ((Sum.inr c, 1) : Comp prm × ℤ) with hst'
  let g : (j : Fin prm.p) → Fin (prm.n j) → ℝ := fun j i =>
    (if st.e = j.val then q * (f (S j i) : ℝ) else 0) +
      (if st.e + 1 = j.val then -q / 4 * (f (S j i) : ℝ) else 0)
  have hG : ∀ j, acc_G prm S Q st' j = acc_G prm S Q st j + g j := by
    intro j; funext i
    simp only [acc_G, Pi.add_apply, g, hst']
    rw [acc_score_corr]
  let cb : Fin prm.p → ℝ := fun j => if j.val + 1 < prm.p then (4 : ℝ) ^ j.val *
    (prm.τ / 4 * ∑ i, (HierADA.regWeights prm.τ (prm.n j) (acc_G prm S Q st j) i - u j i) * g j i +
      prm.τ ^ 2 / 32 * ‖g j‖ ^ 2) else 0
  have hdiff : acc_Psi prm S Q u st' - acc_Psi prm S Q u st ≤ ∑ j, cb j := by
    unfold acc_Psi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    simp only [cb]
    split_ifs with hj
    · rw [← mul_sub, hG j]
      exact mul_le_mul_of_nonneg_left (acc_term_step _ hτ _ (hn j) _ _ _) (by positivity)
    · simp
  set j0 : Fin prm.p := ⟨st.e, by omega⟩ with hj0
  set j1 : Fin prm.p := ⟨st.e + 1, he⟩ with hj1
  have hne : j0 ≠ j1 := by simp [hj0, hj1, Fin.ext_iff]
  have hzero : ∀ j, j ≠ j0 → j ≠ j1 → g j = 0 := by
    intro j h0 h1; funext i
    have a0 : st.e ≠ j.val := fun h => h0 (Fin.ext h.symm)
    have a1 : st.e + 1 ≠ j.val := fun h => h1 (Fin.ext h.symm)
    simp [g, a0, a1]
  have hsum : ∑ j, cb j = cb j0 + cb j1 := by
    apply Finset.sum_eq_add j0 j1 hne
    · intro j _ hj; simp only [cb, hzero j hj.1 hj.2]; simp
    · simp
    · simp
  have hfb : ∀ j i, 0 ≤ (f (S j i) : ℝ) ∧ (f (S j i) : ℝ) ≤ 1 := fun j i => (f (S j i)).2
  have habsq : |q| = 1 := by rcases hq with h | h <;> simp [h]
  have hg0 : g j0 = fun i => q * (f (S j0 i) : ℝ) := by
    funext i; simp [g, hj0]
  have hn0 : ‖g j0‖ ≤ 1 := by
    rw [hg0]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, habsq, one_mul, abs_of_nonneg (hfb j0 i).1]; exact (hfb j0 i).2
  have hs0 : ∑ i, (HierADA.regWeights prm.τ (prm.n j0) (acc_G prm S Q st j0) i - u j0 i) * g j0 i =
      q * (mu prm S Q st j0 f - ∑ i, u j0 i * (f (S j0 i) : ℝ)) := by
    rw [acc_mu_learned _ _ _ _ _ _ (by simp [hj0]; omega), hg0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; ext i; ring
  have hcb0 : cb j0 ≤ (4 : ℝ) ^ st.e * (prm.τ / 4 * (q * (mu prm S Q st j0 f -
      ∑ i, u j0 i * (f (S j0 i) : ℝ))) + prm.τ ^ 2 / 32) := by
    simp only [cb]
    rw [if_pos (by simp [hj0]; omega), hs0]
    have : ‖g j0‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (g j0); nlinarith
    have h4 : (0 : ℝ) ≤ 4 ^ st.e := by positivity
    have : prm.τ ^ 2 / 32 * ‖g j0‖ ^ 2 ≤ prm.τ ^ 2 / 32 := by
      have : 0 ≤ prm.τ ^ 2 / 32 := by positivity
      nlinarith
    simp only [hj0]
    exact mul_le_mul_of_nonneg_left (by linarith) h4
  have hτ0 := hτ.le
  have hA : (0 : ℝ) < 4 ^ st.e := by positivity
  have hu0 := hu j0 (by simp [hj0]; omega)
  have hmu_tr : q * (mu prm S Q st j1 f - mu prm S Q st j0 f) ≥ 31 * prm.τ / 32 := htrig
  by_cases hl : st.e + 2 < prm.p
  · 
    have hg1 : g j1 = fun i => -q / 4 * (f (S j1 i) : ℝ) := by
      funext i; simp [g, hj1]
    have hn1 : ‖g j1‖ ≤ 1 / 4 := by
      rw [hg1]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, habsq, abs_of_nonneg (hfb j1 i).1]
      norm_num; linarith [(hfb j1 i).2]
    have hs1 : ∑ i, (HierADA.regWeights prm.τ (prm.n j1) (acc_G prm S Q st j1) i - u j1 i) *
        g j1 i = -q / 4 * (mu prm S Q st j1 f - ∑ i, u j1 i * (f (S j1 i) : ℝ)) := by
      rw [acc_mu_learned _ _ _ _ _ _ (by simp [hj1]; omega), hg1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; ext i; ring
    have hcb1 : cb j1 ≤ (4 : ℝ) ^ (st.e + 1) * (prm.τ / 4 * (-q / 4 * (mu prm S Q st j1 f -
        ∑ i, u j1 i * (f (S j1 i) : ℝ))) + prm.τ ^ 2 / 32 / 16) := by
      simp only [cb]
      rw [if_pos (by simp [hj1]; omega), hs1]
      have : ‖g j1‖ ^ 2 ≤ 1 / 16 := by
        have := norm_nonneg (g j1); nlinarith
      have h4 : (0 : ℝ) ≤ 4 ^ (st.e + 1) := by positivity
      have : prm.τ ^ 2 / 32 * ‖g j1‖ ^ 2 ≤ prm.τ ^ 2 / 32 / 16 := by
        have : 0 ≤ prm.τ ^ 2 / 32 := by positivity
        nlinarith
      simp only [hj1]
      exact mul_le_mul_of_nonneg_left (by linarith) h4
    have hu1 := hu j1 (by simp [hj1]; omega)
    set a0 := ∑ i, u j0 i * (f (S j0 i) : ℝ)
    set a1 := ∑ i, u j1 i * (f (S j1 i) : ℝ)
    set m0 := mu prm S Q st j0 f
    set m1 := mu prm S Q st j1 f
    have hqa : q * (a1 - a0) ≤ prm.τ / 32 := by
      have : |a1 - a0| ≤ prm.τ / 32 := by
        have := abs_sub_le a1 (populationMean P f) a0
        rw [abs_sub_comm (populationMean P f) a0] at this; linarith
      rcases hq with h | h <;> rw [h] <;> linarith [abs_le.1 this]
    have hX : q * (m0 - a0) + (-q / 4) * 4 * (m1 - a1) ≤ -(30 * prm.τ / 32) := by
      have : q * (m0 - a0) + (-q / 4) * 4 * (m1 - a1) = -(q * (m1 - m0)) + q * (a1 - a0) := by ring
      rw [this]; linarith
    have hpow : (4 : ℝ) ^ (st.e + 1) = 4 * 4 ^ st.e := by rw [pow_succ]; ring
    rw [hpow] at hcb1
    have key : (4 : ℝ) ^ st.e * (prm.τ / 4 * (q * (m0 - a0) + (-q / 4) * 4 * (m1 - a1))) ≤
        (4 : ℝ) ^ st.e * (prm.τ / 4 * (-(30 * prm.τ / 32))) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have e1 : (4 : ℝ) ^ st.e * (prm.τ / 4 * (q * (m0 - a0))) + 4 * 4 ^ st.e * (prm.τ / 4 *
        (-q / 4 * (m1 - a1))) = (4 : ℝ) ^ st.e * (prm.τ / 4 * (q * (m0 - a0) + (-q / 4) * 4 * (m1 - a1))) := by
      ring
    have e2 : (4 : ℝ) ^ st.e * (prm.τ / 4 * (-(30 * prm.τ / 32))) + (4 : ℝ) ^ st.e * (prm.τ ^ 2 / 32)
        + 4 * 4 ^ st.e * (prm.τ ^ 2 / 32 / 16) ≤ -((4 : ℝ) ^ st.e * prm.τ ^ 2 / 16) := by
      have : 0 ≤ (4 : ℝ) ^ st.e * prm.τ ^ 2 := by positivity
      nlinarith
    have : cb j0 + cb j1 ≤ -((4 : ℝ) ^ st.e * prm.τ ^ 2 / 16) := by
      linear_combination hcb0 + hcb1 + key + e2
    linarith [hdiff, hsum]
  · 
    have hj1a : j1.val + 1 = prm.p := by simp [hj1]; omega
    have hcb1 : cb j1 = 0 := by simp only [cb]; rw [if_neg (by omega)]
    have ha1 := hanc j1 hj1a
    set a0 := ∑ i, u j0 i * (f (S j0 i) : ℝ)
    set m0 := mu prm S Q st j0 f
    set m1 := mu prm S Q st j1 f
    have hX : q * (m0 - a0) ≤ -(59 * prm.τ / 64) := by
      have h1 : q * (m1 - a0) ≤ 3 * prm.τ / 64 := by
        have : |m1 - a0| ≤ 3 * prm.τ / 64 := by
          have := abs_sub_le m1 (populationMean P f) a0
          rw [abs_sub_comm (populationMean P f) a0] at this; linarith
        rcases hq with h | h <;> rw [h] <;> linarith [abs_le.1 this]
      have : q * (m0 - a0) = -(q * (m1 - m0)) + q * (m1 - a0) := by ring
      rw [this]; linarith
    have key : (4 : ℝ) ^ st.e * (prm.τ / 4 * (q * (m0 - a0))) ≤
        (4 : ℝ) ^ st.e * (prm.τ / 4 * (-(59 * prm.τ / 64))) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have e2 : (4 : ℝ) ^ st.e * (prm.τ / 4 * (-(59 * prm.τ / 64))) + (4 : ℝ) ^ st.e * (prm.τ ^ 2 / 32)
        ≤ -((4 : ℝ) ^ st.e * prm.τ ^ 2 / 16) := by
      have : 0 ≤ (4 : ℝ) ^ st.e * prm.τ ^ 2 := by positivity
      nlinarith
    have : cb j0 + cb j1 ≤ -((4 : ℝ) ^ st.e * prm.τ ^ 2 / 16) := by
      linear_combination hcb0 + hcb1 + key + e2
    linarith [hdiff, hsum]
end pot
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section inv
variable {X : Type} [Fintype X]
lemma acc_G_init (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) : acc_G prm S Q St.init j = 0 := by
  funext i; simp [acc_G, score, St.init]
lemma acc_Psi_init (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ)
    (hτ : 0 < prm.τ) (hn : ∀ j, 1 ≤ prm.n j) (hp : 1 ≤ prm.p)
    (hpen : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      HierADA.penalty (prm.n j) (u j) ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2) :
    acc_Psi prm S Q u St.init ≤ 1 := by
  unfold acc_Psi
  have hpR : (0 : ℝ) < prm.p := by exact_mod_cast (show 0 < prm.p by omega)
  calc _ ≤ ∑ _j : Fin prm.p, (1 / (prm.p : ℝ)) := by
        apply Finset.sum_le_sum; intro j _
        split_ifs with hj
        · rw [acc_G_init]
          have h0 := acc_Phi_zero prm.τ hτ (prm.n j) (hn j)
          have hob : HierADA.objective prm.τ (prm.n j) 0 (u j) =
              -HierADA.penalty (prm.n j) (u j) := by
            unfold HierADA.objective
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub]
          rw [hob]
          have hpj := hpen j hj
          have h4 : ((2 : ℝ) ^ j.val) ^ 2 = 4 ^ j.val := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, mul_pow, Real.sq_sqrt hpR.le, h4, one_pow] at hpj
          have h4p : (0 : ℝ) < 4 ^ j.val := by positivity
          calc (4 : ℝ) ^ j.val * (HierADA.Phi prm.τ (prm.n j) 0 - -HierADA.penalty (prm.n j) (u j))
              ≤ 4 ^ j.val * (1 / (4 ^ j.val * prm.p)) := by
                apply mul_le_mul_of_nonneg_left _ h4p.le; linarith
            _ = 1 / prm.p := by field_simp
        · positivity
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
lemma acc_W_corr (prm : Prm) (st : St) (c : Fin prm.p × Fin prm.Bmax) (he : st.e + 1 < prm.p) :
    acc_W prm (St.step st ((Sum.inr c, 1) : Comp prm × ℤ)) = acc_W prm st + 4 ^ st.e := by
  rw [acc_step_inr_one]
  unfold acc_W
  have hmem : st.e ∈ Finset.range (prm.p - 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have : ∑ x ∈ (Finset.range (prm.p - 1)).erase st.e,
      (4 : ℝ) ^ x * (Function.update st.T st.e (st.T st.e + 1) x : ℝ) =
      ∑ x ∈ (Finset.range (prm.p - 1)).erase st.e, (4 : ℝ) ^ x * (st.T x : ℝ) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only
  rw [this, Function.update_self]; push_cast; ring
lemma acc_W_single (prm : Prm) (st : St) (he : st.e + 1 < prm.p) :
    (4 : ℝ) ^ st.e * (st.T st.e : ℝ) ≤ acc_W prm st := by
  unfold acc_W
  have hmem : st.e ∈ Finset.range (prm.p - 1) := Finset.mem_range.2 (by omega)
  exact Finset.single_le_sum (f := fun e => (4 : ℝ) ^ e * (st.T e : ℝ))
    (fun i _ => by positivity) hmem
lemma acc_Psi_congr (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st st' : St)
    (h : ∀ j x, score Q st' j x = score Q st j x) :
    acc_Psi prm S Q u st' = acc_Psi prm S Q u st := by
  have : ∀ j, acc_G prm S Q st' j = acc_G prm S Q st j := fun j => funext fun i => h _ _
  unfold acc_Psi; simp only [this]
def acc_cnt (prm : Prm) (st : St) : ℕ :=
  (2 * prm.p - 1) * (st.ans.length + st.corr.length) + 2 * st.e + (if st.sg then 1 else 0)
structure acc_Inv (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st : St) :
    Prop where
  e_le : st.e + 1 ≤ prm.p
  sg_lt : st.sg = true → st.e + 1 < prm.p
  corr_le : ∀ c ∈ st.corr, c.2.2 ≤ st.ans.length
  ans_le : st.ans.length ≤ prm.k
  corr_W : (st.corr.length : ℝ) ≤ acc_W prm st
  pot : acc_Psi prm S Q u st + prm.τ ^ 2 / 16 * acc_W prm st ≤ acc_Psi prm S Q u St.init
  scan : ∀ e' (h1 : e' + 1 < prm.p), e' < st.e →
    |mu prm S Q st ⟨e' + 1, h1⟩ (Q st.ans) - mu prm S Q st ⟨e', by omega⟩ (Q st.ans)| <
      33 * prm.τ / 32
  half : ∀ e0 (h1 : e0 + 1 < prm.p), e0 = st.e → st.sg = true →
    mu prm S Q st ⟨e0 + 1, h1⟩ (Q st.ans) - mu prm S Q st ⟨e0, by omega⟩ (Q st.ans) <
      33 * prm.τ / 32
  acc : ∀ t (ht : t < st.ans.length),
    |prm.γ * ((st.ans[t]'ht : ℤ) : ℝ) - populationMean P (Q (st.ans.take t))| ≤
      4 * prm.p * prm.τ
lemma acc_Inv_init (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ)
    (hp : 1 ≤ prm.p) : acc_Inv prm P S Q u St.init where
  e_le := by show 0 + 1 ≤ prm.p; omega
  sg_lt := by simp [St.init]
  corr_le := by simp [St.init]
  ans_le := by simp [St.init]
  corr_W := by simp [St.init, acc_W]
  pot := by
    have : acc_W prm St.init = 0 := by simp [acc_W, St.init]
    rw [this]; simp
  scan := by intro e' h1 h; simp [St.init] at h
  half := by intro e0 h1 _ h; simp [St.init] at h
  acc := by intro t ht; simp [St.init] at ht
lemma acc_cnt_lt (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ) (st : St)
    (hI : acc_Inv prm P S Q u st) :
    acc_cnt prm st < (2 * prm.p - 1) * (st.ans.length + st.corr.length + 1) := by
  have h1 := hI.e_le
  have h2 := hI.sg_lt
  unfold acc_cnt
  rw [Nat.mul_succ]
  cases hs : st.sg
  · simp only [Bool.false_eq_true, if_false]; omega
  · have := h2 hs; simp only [if_true]; omega
lemma acc_tele (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (f : StatisticalQuery X) (hp : 1 ≤ prm.p)
    (hscan : ∀ e' (h1 : e' + 1 < prm.p), e' < st.e →
      |mu prm S Q st ⟨e' + 1, h1⟩ f - mu prm S Q st ⟨e', by omega⟩ f| < 33 * prm.τ / 32) :
    ∀ m (hm : m < prm.p), m ≤ st.e →
      |mu prm S Q st ⟨m, hm⟩ f - mu prm S Q st ⟨0, by omega⟩ f| ≤ m * (33 * prm.τ / 32) := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro hm hme
    have h1 := ih (by omega) (by omega)
    have h2 := hscan m hm (by omega)
    have := abs_sub_le (mu prm S Q st ⟨m + 1, hm⟩ f) (mu prm S Q st ⟨m, by omega⟩ f)
      (mu prm S Q st ⟨0, by omega⟩ f)
    push_cast
    linarith
lemma acc_answer_bound (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (f : StatisticalQuery X)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (z : ℤ) (hz : prm.γ * |(z : ℝ)| ≤ prm.τ / 64) (he : st.e + 1 = prm.p)
    (hscan : ∀ e' (h1 : e' + 1 < prm.p), e' < st.e →
      |mu prm S Q st ⟨e' + 1, h1⟩ f - mu prm S Q st ⟨e', by omega⟩ f| < 33 * prm.τ / 32)
    (hanc : |mu prm S Q st ⟨st.e, by omega⟩ f - populationMean P f| ≤ prm.τ / 32) :
    |prm.γ * (((⌊mu prm S Q st ⟨0, by omega⟩ f / prm.γ⌋ + z : ℤ)) : ℝ) - populationMean P f| ≤
      4 * prm.p * prm.τ := by
  have ht := acc_tele prm S Q st f (by omega) hscan st.e (by omega) le_rfl
  set m0 := mu prm S Q st ⟨0, by omega⟩ f
  set m1 := mu prm S Q st ⟨st.e, by omega⟩ f
  have hfl1 : (⌊m0 / prm.γ⌋ : ℝ) ≤ m0 / prm.γ := Int.floor_le _
  have hfl2 : m0 / prm.γ < (⌊m0 / prm.γ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hA : prm.γ * (⌊m0 / prm.γ⌋ : ℝ) ≤ m0 := by
    have := mul_le_mul_of_nonneg_left hfl1 hγ.le
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  have hB : m0 < prm.γ * (⌊m0 / prm.γ⌋ : ℝ) + prm.γ := by
    have := mul_lt_mul_of_pos_left hfl2 hγ
    rw [mul_div_cancel₀ _ hγ.ne', mul_add, mul_one] at this; exact this
  have hz' : |prm.γ * (z : ℝ)| ≤ prm.τ / 64 := by rw [abs_mul, abs_of_pos hγ]; exact hz
  have hpe : (st.e : ℝ) + 1 = prm.p := by exact_mod_cast he
  have hp2 : (2 : ℝ) ≤ prm.p := by exact_mod_cast hp
  have hpt : 2 * prm.τ ≤ prm.p * prm.τ := mul_le_mul_of_nonneg_right hp2 hτ.le
  have hse : (st.e : ℝ) = prm.p - 1 := by linarith
  rw [hse] at ht
  push_cast
  rw [abs_le] at ht hanc hz' ⊢
  constructor <;> nlinarith
lemma acc_Inv_step (prm : Prm) (P : PMF X) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (u : (j : Fin prm.p) → Fin (prm.n j) → ℝ)
    (h : Hist (Comp prm)) (c : Comp prm) (η : Fin (prm.F + 1) → ℤ)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hη : ∀ i, prm.γ * |(η i : ℝ)| ≤ prm.τ / 64)
    (hI : acc_Inv prm P S Q u (fold h))
    (hnext : next prm h = some c)
    (hgood : (fold h).ans.length < prm.k →
      (∀ j : Fin prm.p, j.val + 1 < prm.p →
        |∑ i, u j i * (Q (fold h).ans (S j i) : ℝ) - populationMean P (Q (fold h).ans)| ≤
          prm.τ / 64) ∧
      (∀ j : Fin prm.p, j.val + 1 = prm.p →
        |∑ i, (1 / (prm.n j : ℝ)) * (Q (fold h).ans (S j i) : ℝ) -
          populationMean P (Q (fold h).ans)| ≤ prm.τ / 32)) :
    acc_Inv prm P S Q u (St.step (fold h) (c, resp prm S Q c h η)) ∧
      acc_cnt prm (fold h) + 1 ≤ acc_cnt prm (St.step (fold h) (c, resp prm S Q c h η)) := by
  have hγη : ∀ v : ℤ, (v = 0 ∨ ∃ i, v = η i) → |prm.γ * (v : ℝ)| ≤ prm.τ / 64 := by
    rintro v (rfl | ⟨i, rfl⟩)
    · simp; positivity
    · rw [abs_mul, abs_of_pos hγ]; exact hη i
  have hη0 : |prm.γ * (η 0 : ℝ)| ≤ prm.τ / 64 := hγη _ (Or.inr ⟨0, rfl⟩)
  rcases c with t | ⟨⟨e1, he1⟩, φ⟩
  · 
    obtain ⟨hne, hk⟩ := acc_next_inl prm h t hnext
    have heq : (fold h).e + 1 = prm.p := by have := hI.e_le; omega
    have hsg : (fold h).sg = false := by
      cases hs : (fold h).sg
      · rfl
      · exact absurd (hI.sg_lt hs) hne
    rw [acc_resp_inl prm S Q h t η (by omega)]
    set st := fold h with hst
    set r := ⌊mu prm S Q st ⟨0, by omega⟩ (Q st.ans) / prm.γ⌋ + η 0 with hr
    have hsc : ∀ j x, score Q (St.step st ((Sum.inl t, r) : Comp prm × ℤ)) j x =
        score Q st j x := fun j x => acc_score_ans Q st t r hI.corr_le j x
    set st' := St.step st ((Sum.inl t, r) : Comp prm × ℤ) with hst'
    have hans : st'.ans = st.ans ++ [r] := by rw [hst', acc_step_inl]
    have hcorr : st'.corr = st.corr := by rw [hst', acc_step_inl]
    have hT : st'.T = st.T := by rw [hst', acc_step_inl]
    have he' : st'.e = 0 := by rw [hst', acc_step_inl]
    have hsg' : st'.sg = false := by rw [hst', acc_step_inl]
    have hW : acc_W prm st' = acc_W prm st := by unfold acc_W; rw [hT]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [he']; omega
    · intro h'; rw [hsg'] at h'; simp at h'
    · intro c hc; rw [hcorr] at hc; have := hI.corr_le c hc; rw [hans]; simp; omega
    · rw [hans]; simp; omega
    · rw [hcorr, hW]; exact hI.corr_W
    · rw [acc_Psi_congr prm S Q u st _ hsc, hW]; exact hI.pot
    · intro e' h1 h'; rw [he'] at h'; omega
    · intro e0 h1 _ h'; rw [hsg'] at h'; simp at h'
    · rw [hans]
      intro t' ht'
      simp only [List.length_append, List.length_singleton] at ht'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with hlt | heq'
      · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
        exact hI.acc t' hlt
      · subst heq'
        have h1 : (st.ans ++ [r])[st.ans.length]'(by simp) = r := by simp
        have h2 : (st.ans ++ [r]).take st.ans.length = st.ans := by simp
        rw [h1, h2, hr]
        have hanc : |mu prm S Q st ⟨st.e, by omega⟩ (Q st.ans) - populationMean P (Q st.ans)| ≤
            prm.τ / 32 := by
          rw [acc_mu_anchor prm S Q st ⟨st.e, by omega⟩ _ heq]
          exact (hgood hk).2 ⟨st.e, by omega⟩ heq
        exact acc_answer_bound prm P S Q st (Q st.ans) hp hτ hγ hγτ (η 0) (hη 0) heq
          (hI.scan) hanc
    · unfold acc_cnt
      rw [hans, hcorr, he', hsg', hsg]
      simp only [List.length_append, List.length_singleton, Bool.false_eq_true, if_false]
      rw [show st.ans.length + 1 + st.corr.length = (st.ans.length + st.corr.length) + 1 by omega,
        Nat.mul_succ]
      omega
  · 
    obtain ⟨he, hk, hce⟩ := acc_next_inr prm h _ hnext
    simp only at hce
    subst hce
    obtain ⟨v, hv, hresp⟩ := acc_resp_inr prm S Q h ⟨(fold h).e, he1⟩ φ η he
    rw [hresp]
    set st := fold h with hst
    have hv' := hγη v hv
    rw [abs_le] at hv' hη0
    by_cases hcond : prm.τ + prm.γ * (η 0 : ℝ) ≤ (if st.sg then -1 else 1) *
        (mu prm S Q st ⟨st.e + 1, he⟩ (Q st.ans) - mu prm S Q st ⟨st.e, he1⟩ (Q st.ans)) +
          prm.γ * (v : ℝ)
    · 
      rw [if_pos hcond]
      have htrig : 31 * prm.τ / 32 ≤ ((if st.sg then -1 else 1 : ℤ) : ℝ) *
          (mu prm S Q st ⟨st.e + 1, he⟩ (Q st.ans) - mu prm S Q st ⟨st.e, by omega⟩ (Q st.ans)) := by
        have hqq : ((if st.sg then -1 else 1 : ℤ) : ℝ) = (if st.sg then -1 else 1 : ℝ) := by
          split <;> simp
        rw [hqq]; linarith
      obtain ⟨hgu, hga⟩ := hgood hk
      have hPsi := acc_Psi_corr prm P S Q u st (⟨st.e, he1⟩, φ) hτ hn he hgu
        (fun j hj => by rw [acc_mu_anchor prm S Q st j _ hj]; exact hga j hj) htrig
      have hW := acc_W_corr prm st (⟨st.e, he1⟩, φ) he
      set st' := St.step st ((Sum.inr (⟨st.e, he1⟩, φ), 1) : Comp prm × ℤ) with hst'
      have hans : st'.ans = st.ans := by rw [hst', acc_step_inr_one]
      have hcorr : st'.corr = st.corr ++ [(st.e, if st.sg then -1 else 1, st.ans.length)] := by
        rw [hst', acc_step_inr_one]
      have he' : st'.e = 0 := by rw [hst', acc_step_inr_one]
      have hsg' : st'.sg = false := by rw [hst', acc_step_inr_one]
      have h4 : (1 : ℝ) ≤ 4 ^ st.e := one_le_pow₀ (by norm_num)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [he']; omega
      · intro h'; rw [hsg'] at h'; simp at h'
      · intro c hc; rw [hcorr] at hc; rw [hans]
        rcases List.mem_append.1 hc with hc | hc
        · exact hI.corr_le c hc
        · rw [List.mem_singleton] at hc; rw [hc]
      · rw [hans]; exact hI.ans_le
      · rw [hcorr, hW]
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        linarith [hI.corr_W]
      · rw [hW]; linarith [hI.pot]
      · intro e' h1 h'; rw [he'] at h'; omega
      · intro e0 h1 _ h'; rw [hsg'] at h'; simp at h'
      · rw [hans]; exact hI.acc
      · rw [show acc_cnt prm (fold h) = acc_cnt prm st from rfl]
        unfold acc_cnt
        rw [hans, hcorr, he', hsg']
        simp only [List.length_append, List.length_singleton, Bool.false_eq_true, if_false]
        have hs1 : (if st.sg = true then 1 else 0) ≤ 1 := by split <;> omega
        generalize (if st.sg = true then 1 else 0) = s at hs1 ⊢
        rw [show st.ans.length + (st.corr.length + 1) = (st.ans.length + st.corr.length) + 1 by omega,
          Nat.mul_succ]
        omega
    · 
      rw [if_neg hcond]
      have hq : (if st.sg then -1 else 1 : ℝ) *
          (mu prm S Q st ⟨st.e + 1, he⟩ (Q st.ans) - mu prm S Q st ⟨st.e, he1⟩ (Q st.ans)) <
            33 * prm.τ / 32 := by
        push Not at hcond; linarith
      have h01 : (0 : ℤ) ≠ 1 := by norm_num
      have hsc : ∀ j x, score Q (St.step st ((Sum.inr (⟨st.e, he1⟩, φ), 0) : Comp prm × ℤ)) j x =
          score Q st j x := fun j x => acc_score_fail Q st _ 0 h01 j x
      set st' := St.step st ((Sum.inr (⟨st.e, he1⟩, φ), 0) : Comp prm × ℤ) with hst'
      have hmu : ∀ j f, mu prm S Q st' j f = mu prm S Q st j f := acc_mu_congr prm S Q st st' hsc
      have hans : st'.ans = st.ans := by
        rw [hst', acc_step_inr_ne _ _ _ h01]; split <;> rfl
      have hcorr : st'.corr = st.corr := by
        rw [hst', acc_step_inr_ne _ _ _ h01]; split <;> rfl
      have hT : st'.T = st.T := by
        rw [hst', acc_step_inr_ne _ _ _ h01]; split <;> rfl
      have hW : acc_W prm st' = acc_W prm st := by unfold acc_W; rw [hT]
      have hPsi : acc_Psi prm S Q u st' = acc_Psi prm S Q u st := acc_Psi_congr prm S Q u st st' hsc
      cases hs : st.sg
      · have he' : st'.e = st.e := by rw [hst', acc_step_inr_ne _ _ _ h01, hs]; rfl
        have hsg' : st'.sg = true := by rw [hst', acc_step_inr_ne _ _ _ h01, hs]; rfl
        simp only [hs, Bool.false_eq_true, if_false, one_mul] at hq
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [he']; exact hI.e_le
        · intro _; rw [he']; exact he
        · rw [hcorr, hans]; exact hI.corr_le
        · rw [hans]; exact hI.ans_le
        · rw [hcorr, hW]; exact hI.corr_W
        · rw [hPsi, hW]; exact hI.pot
        · intro e' h1 h'
          rw [he'] at h'
          simp only [hans, hmu]
          exact hI.scan e' h1 h'
        · intro e0 h1 he0 _
          rw [he'] at he0
          subst he0
          simp only [hans, hmu]
          exact hq
        · rw [hans]; exact hI.acc
        · rw [show acc_cnt prm (fold h) = acc_cnt prm st from rfl]
          unfold acc_cnt
          rw [hans, hcorr, he', hsg', hs]
          simp only [Bool.false_eq_true, if_false, if_true]
          omega
      · have he' : st'.e = st.e + 1 := by rw [hst', acc_step_inr_ne _ _ _ h01, hs]; rfl
        have hsg' : st'.sg = false := by rw [hst', acc_step_inr_ne _ _ _ h01, hs]; rfl
        simp only [hs, if_true] at hq
        have hhalf := hI.half st.e he rfl hs
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [he']; omega
        · intro h'; rw [hsg'] at h'; simp at h'
        · rw [hcorr, hans]; exact hI.corr_le
        · rw [hans]; exact hI.ans_le
        · rw [hcorr, hW]; exact hI.corr_W
        · rw [hPsi, hW]; exact hI.pot
        · intro e' h1 h'
          rw [he'] at h'
          simp only [hans, hmu]
          rcases Nat.lt_succ_iff_lt_or_eq.1 h' with hlt | heq'
          · exact hI.scan e' h1 hlt
          · subst heq'
            rw [abs_lt]; constructor <;> linarith
        · intro e0 h1 _ h'; rw [hsg'] at h'; simp at h'
        · rw [hans]; exact hI.acc
        · rw [show acc_cnt prm (fold h) = acc_cnt prm st from rfl]
          unfold acc_cnt
          rw [hans, hcorr, he', hsg', hs]
          simp only [Bool.false_eq_true, if_false, if_true]
          omega
end inv
theorem acc_main {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X) (ω : Seed prm)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (hB : ∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊)
    (hBmax : ∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax)
    (hF : ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hnoise : ∀ c i, prm.γ * |(ω c i : ℝ)| ≤ prm.τ / 64)
    (href : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
        HierADA.penalty (prm.n j) u ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2 ∧
        ∀ t < prm.k,
          |∑ i, u i * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
            populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 64)
    (hanchor : ∀ j : Fin prm.p, j.val + 1 = prm.p → ∀ t < prm.k,
      |∑ i, (1 / (prm.n j : ℝ)) * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
        populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 32) :
    (fold (trans prm S Q ω)).ans.length = prm.k ∧
      ∀ t (ht : t < (fold (trans prm S Q ω)).ans.length),
        |prm.γ * ((fold (trans prm S Q ω)).ans[t] : ℝ) -
          populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ 4 * prm.p * prm.τ := by
  have hp1 : 1 ≤ prm.p := by omega
  choose! u hu using href
  set T := trans prm S Q ω with hTdef
  have hval : (proc prm S Q).Valid prm.F T := Proc.run_valid (proc prm S Q) ω prm.F
  obtain ⟨hlen, hnx, hstop⟩ := hval
  have key : ∀ i, i ≤ T.length →
      acc_Inv prm P S Q u (fold (T.take i)) ∧ i ≤ acc_cnt prm (fold (T.take i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [List.take_zero]
      exact ⟨acc_Inv_init prm P S Q u hp1, Nat.zero_le _⟩
    | succ i ih =>
      intro hi
      have hi' : i < T.length := by omega
      obtain ⟨hI, hc⟩ := ih hi'.le
      rw [acc_fold_take_succ T i hi']
      have hTi : T[i] = ((T[i]).1, resp prm S Q (T[i]).1 (T.take i) (ω (T[i]).1)) :=
        Prod.ext rfl (Proc.run_resp (proc prm S Q) ω prm.F i hi')
      rw [hTi]
      have hgood : (fold (T.take i)).ans.length < prm.k →
          (∀ j : Fin prm.p, j.val + 1 < prm.p →
            |∑ i', u j i' * (Q (fold (T.take i)).ans (S j i') : ℝ) -
              populationMean P (Q (fold (T.take i)).ans)| ≤ prm.τ / 64) ∧
          (∀ j : Fin prm.p, j.val + 1 = prm.p →
            |∑ i', (1 / (prm.n j : ℝ)) * (Q (fold (T.take i)).ans (S j i') : ℝ) -
              populationMean P (Q (fold (T.take i)).ans)| ≤ prm.τ / 32) := by
        intro hk
        have e := acc_ans_take T i
        rw [e]
        exact ⟨fun j hj => (hu j hj).2.2 _ hk, fun j hj => hanchor j hj _ hk⟩
      obtain ⟨h1, h2⟩ := acc_Inv_step prm P S Q u (T.take i) (T[i]).1 (ω (T[i]).1) hp hτ hγ hγτ
        hn (hnoise _) hI (hnx i hi') hgood
      exact ⟨h1, by omega⟩
  obtain ⟨hI, hcnt⟩ := key T.length le_rfl
  rw [List.take_length] at hI hcnt
  have hPsi0 := acc_Psi_nonneg prm S Q u (fold T) hτ hn (fun j hj => (hu j hj).1)
  have hPsiI := acc_Psi_init prm S Q u hτ hn hp1 (fun j hj => (hu j hj).2.1)
  have hpot := hI.pot
  have hτ2 : 0 < prm.τ ^ 2 := by positivity
  have hW : acc_W prm (fold T) ≤ 16 / prm.τ ^ 2 := by
    rw [le_div_iff₀ hτ2]; linarith
  have hcW := hI.corr_W
  have hTF : T.length < prm.F := by
    rcases lt_or_eq_of_le hlen with h | h
    · exact h
    · exfalso
      have hlt := acc_cnt_lt prm P S Q u (fold T) hI
      have hcR : (T.length : ℝ) < ((2 * prm.p - 1 : ℕ) : ℝ) *
          ((fold T).ans.length + (fold T).corr.length + 1) := by
        have : T.length < (2 * prm.p - 1) * ((fold T).ans.length + (fold T).corr.length + 1) := by
          omega
        exact_mod_cast this
      have hM : (0 : ℝ) ≤ ((2 * prm.p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hak : ((fold T).ans.length : ℝ) ≤ prm.k := by exact_mod_cast hI.ans_le
      have : ((2 * prm.p - 1 : ℕ) : ℝ) * ((fold T).ans.length + (fold T).corr.length + 1) ≤
          ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hM
      rw [h] at hcR
      linarith
  have hnone := hstop hTF
  have hlenk : (fold T).ans.length = prm.k := by
    rcases acc_next_none prm T hnone with h | ⟨he, hb⟩
    · have := hI.ans_le; omega
    · exfalso
      have hBe := hB _ he
      have hBm := hBmax _ he
      have hTe : prm.B (fold T).e ≤ (fold T).T (fold T).e := by
        by_contra hc
        exact hb ⟨lt_of_not_ge hc, lt_of_lt_of_le (lt_of_not_ge hc) hBm⟩
      have h1 : (32 / ((4 : ℝ) ^ (fold T).e * prm.τ ^ 2)) ≤ (fold T).T (fold T).e := by
        calc _ ≤ (⌈32 / ((4 : ℝ) ^ (fold T).e * prm.τ ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
          _ = prm.B (fold T).e := by rw [hBe]
          _ ≤ _ := by exact_mod_cast hTe
      have h2 := acc_W_single prm (fold T) he
      have h4 : (0 : ℝ) < 4 ^ (fold T).e := by positivity
      have h3 : 32 / prm.τ ^ 2 ≤ (4 : ℝ) ^ (fold T).e * (fold T).T (fold T).e := by
        rw [div_le_iff₀ (by positivity)] at h1
        rw [div_le_iff₀ hτ2]; linarith
      have h5 : (16 : ℝ) / prm.τ ^ 2 < 32 / prm.τ ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) hτ2
      linarith
  exact ⟨hlenk, fun t ht => hI.acc t ht⟩
theorem accuracy {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X) (ω : Seed prm)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (hB : ∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊)
    (hBmax : ∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax)
    (hF : ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hnoise : ∀ c i, prm.γ * |(ω c i : ℝ)| ≤ prm.τ / 64)
    (href : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
        HierADA.penalty (prm.n j) u ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2 ∧
        ∀ t < prm.k,
          |∑ i, u i * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
            populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 64)
    (hanchor : ∀ j : Fin prm.p, j.val + 1 = prm.p → ∀ t < prm.k,
      |∑ i, (1 / (prm.n j : ℝ)) * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
        populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 32) :
    (fold (trans prm S Q ω)).ans.length = prm.k ∧
      ∀ t (ht : t < (fold (trans prm S Q ω)).ans.length),
        |prm.γ * ((fold (trans prm S Q ω)).ans[t] : ℝ) -
          populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ 4 * prm.p * prm.τ := by
  exact acc_main prm P S Q ω hp hτ hγ hγτ hB hBmax hF hn hnoise href hanchor
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X) (ω : Seed prm)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (hB : ∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊)
    (hBmax : ∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax)
    (hF : ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hnoise : ∀ c i, prm.γ * |(ω c i : ℝ)| ≤ prm.τ / 64)
    (href : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
        HierADA.penalty (prm.n j) u ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2 ∧
        ∀ t < prm.k,
          |∑ i, u i * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
            populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 64)
    (hanchor : ∀ j : Fin prm.p, j.val + 1 = prm.p → ∀ t < prm.k,
      |∑ i, (1 / (prm.n j : ℝ)) * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
        populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 32) :
    (fold (trans prm S Q ω)).ans.length = prm.k ∧
      ∀ t (ht : t < (fold (trans prm S Q ω)).ans.length),
        |prm.γ * ((fold (trans prm S Q ω)).ans[t] : ℝ) -
          populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ 4 * prm.p * prm.τ := @HADA.accuracy X _ prm P S Q ω hp hτ hγ hγτ hB hBmax hF hn hnoise href hanchor
