-- Prove2me | solution 1 for CFLOutliers.appendixB_operation_count
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:18:51.144079+00:00
-- url     : https://prove2.me/submissions/74206728-af99-4845-b576-0b882c4a8f1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Definitions.hex_d6.hex_3a.Def_CFLOutliers_LocalRun
import Theorems.hex_af.hex_78.Thm_CFLOutliers_certificates_upper_bound
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open CFLOutliers Finset

private lemma p2m1072_phi_eq_star {I : Inst} (lam : ℝ) (S : Sol I)
    (hS : PenaltyOptimal lam S) :
    Phi lam S = PhiStar I lam S.openSet := by
  classical
  have hmem : S.σ ∈ feasAssign I S.openSet := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1.1, hS.1.2⟩
  have hmin :
      (feasAssign I S.openSet).inf'
        ⟨_, reject_all_mem_feasAssign I S.openSet⟩ (penCost I lam) =
        penCost I lam S.σ := by
    apply le_antisymm
    · exact Finset.inf'_le (penCost I lam) hmem
    · apply Finset.le_inf'
      intro σ hσ
      obtain ⟨_, hinto, hcap⟩ := Finset.mem_filter.mp hσ
      exact hS.2 σ hinto hcap
  unfold PhiStar
  rw [hmin]
  simp only [Phi, cost, cf, cs, rej, penCost, add_assoc]

private lemma p2m1072_optimal_initial {I : Inst} (lam : ℝ) (S0 S : Sol I)
    (h0 : S0.CapFeasible) (hS : PenaltyOptimal lam S)
    (hopen : S.openSet = S0.openSet) :
    Phi lam S ≤ Phi lam S0 := by
  have h := hS.2 S0.σ (by simpa [hopen] using h0.1) h0.2
  simp only [Phi, cost, cf, cs, rej, penCost] at *
  rw [hopen]
  linarith

private lemma p2m1072_step_descent (I : Inst) (hI : I.Std)
    (lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (S S' : Sol I) (hS : S.CapFeasible)
    (hstep : LocalStep lam τ S S') :
    Phi lam S' + τ ≤ Phi lam S := by
  rcases hstep with ⟨hmove, hopt⟩
  have heq := p2m1072_phi_eq_star lam S' hopt
  rcases hmove with hAdd | hOpen | hClose
  · rcases hAdd with ⟨t, hclosed, hchange, hopen⟩
    rw [hopen] at heq
    unfold addChange at hchange
    linarith
  · rcases hOpen with ⟨t, K, hadm, hchange, hopen⟩
    have hbound :=
      (CFLOutliers.certificates_upper_bound I hI lam hlam S hS).1 t K hadm
    rw [hopen] at heq
    linarith
  · rcases hClose with ⟨s, T, a, hadm, hchange, hopen⟩
    have hbound :=
      (CFLOutliers.certificates_upper_bound I hI lam hlam S hS).2 s T a hadm
    rw [hopen] at heq
    linarith

private lemma p2m1072_run_total (I : Inst) (hI : I.Std)
    (lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (S0 S : Sol I) (N : ℕ) (h0 : S0.CapFeasible)
    (hrun : LocalRun lam τ S0 S N) :
    Phi lam S + (N : ℝ) * τ ≤ Phi lam S0 := by
  rcases hrun with ⟨seq, hopen, hopt, hsteps, hlast, hterminal⟩
  have hseq : ∀ k : ℕ, k ≤ N →
      PenaltyOptimal lam (seq k) ∧
        Phi lam (seq k) + (k : ℝ) * τ ≤ Phi lam S0 := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨hopt, ?_⟩
        simpa using p2m1072_optimal_initial lam S0 (seq 0) h0 hopt hopen
    | succ k ih =>
        intro hk
        have hkN : k < N := by omega
        have hprev := ih (by omega)
        have hstep := hsteps k hkN
        have hdec := p2m1072_step_descent I hI lam τ hlam hτ
            (seq k) (seq (k + 1)) hprev.1.1 hstep
        refine ⟨hstep.2, ?_⟩
        simp only [Nat.cast_succ]
        linarith [hprev.2]
  simpa [hlast] using (hseq N (le_refl N)).2

private lemma p2m1072_phi_nonnegative (I : Inst) (hI : I.Std)
    (lam : ℝ) (hlam : 0 ≤ lam) (S : Sol I) :
    0 ≤ Phi lam S := by
  classical
  have hd : ∀ x y, 0 ≤ I.c x y := by
    intro x y
    have htri := hI.1.2.2 x y x
    rw [hI.1.1 x, hI.1.2.1 y x] at htri
    linarith
  have hcf : 0 ≤ cf S := by
    exact Finset.sum_nonneg (fun i _ => hI.2.1 i)
  have hcs : 0 ≤ cs S := by
    unfold cs acs
    apply Finset.sum_nonneg
    intro j hj
    cases heq : S.σ j with
    | none => simp [heq]
    | some i => simpa [heq, Inst.cFC] using hd (Sum.inl i) (Sum.inr j)
  have hcard : (aserved S.σ).card ≤ I.n := by
    simpa using Finset.card_le_univ (aserved S.σ)
  have hrej : 0 ≤ rej S := by
    exact sub_nonneg.mpr (by exact_mod_cast hcard)
  exact add_nonneg (add_nonneg hcf hcs) (mul_nonneg hlam hrej)

private lemma p2m1072_grid_raise (I : Inst) (η : ℝ) (hη : 0 ≤ η)
    (k : ℕ) (S : Sol I) :
    Phi (((k + 1 : ℕ) : ℝ) * η) S ≤
      Phi ((k : ℝ) * η) S + (I.n : ℝ) * η := by
  have hrej : rej S ≤ (I.n : ℝ) := by
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hrej hη
  simp only [Phi, Nat.cast_add, Nat.cast_one]
  nlinarith

theorem solution (I : Inst) (hI : I.Std) (η τ : ℝ) (hη : 0 < η) (hτ : 0 < τ)
    (K : ℕ) (S : ℕ → Sol I) (N : ℕ → ℕ) (h0 : S 0 = Sol.empty I)
    (hrun : ∀ k, 1 ≤ k → k ≤ K →
      LocalRun ((k : ℝ) * η) τ (S (k - 1)) (S k) (N k)) :
    ((∑ k ∈ Icc 1 K, N k : ℕ) : ℝ) * τ ≤ (I.n : ℝ) * K * η := by
  classical
  have hcap : ∀ k : ℕ, k ≤ K → (S k).CapFeasible := by
    intro k hk
    cases k with
    | zero =>
        rw [h0]
        constructor
        · intro j i hi
          simp [Sol.empty] at hi
        · intro i
          simp [Sol.empty, aload]
    | succ k =>
        obtain ⟨seq, hopen, hopt, hsteps, hlast, hterm⟩ :=
          hrun (k + 1) (by omega) hk
        exact hterm.1.1
  have htel : ∀ k : ℕ, k ≤ K →
      ((∑ i ∈ Icc 1 k, N i : ℕ) : ℝ) * τ +
        Phi ((k : ℝ) * η) (S k) ≤ (I.n : ℝ) * k * η := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [h0, Phi, cost, cf, cs, acs, Sol.empty]
    | succ k ih =>
        intro hk
        have hkK : k ≤ K := by omega
        have hi := ih hkK
        have hr := hrun (k + 1) (by omega) hk
        simp only [Nat.add_sub_cancel] at hr
        have hlocal := p2m1072_run_total I hI
          (((k + 1 : ℕ) : ℝ) * η) τ
          (mul_nonneg (Nat.cast_nonneg _) hη.le) hτ
          (S k) (S (k + 1)) (N (k + 1)) (hcap k hkK) hr
        have hgrid := p2m1072_grid_raise I η hη.le k (S k)
        rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] at *
        nlinarith
  have hf := htel K (le_refl K)
  have hnonneg := p2m1072_phi_nonnegative I hI ((K : ℝ) * η)
    (mul_nonneg (Nat.cast_nonneg _) hη.le) (S K)
  linarith
