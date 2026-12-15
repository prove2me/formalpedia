-- Prove2me | solution 1 for BrownSharedSignals.Fluid.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:12:50.844868+00:00
-- url     : https://prove2.me/submissions/06719be8-19b4-4af2-8630-996e606d9e02

import Definitions.hex_90.hex_86.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

theorem p31_marg {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (m : ∀ i, β i → ℝ) (hm1 : ∀ i, ∑ b, m i b = 1) (s : ∀ i, β i) (i : ι) :
    ∑ x : (∀ i, β i), (if x i = s i then ∏ j, m j (x j) else 0) = m i (s i) := by
  have key : ∀ x : (∀ i, β i), (if x i = s i then ∏ j, m j (x j) else 0) =
      ∏ j, (if j = i → x j = s j then m j (x j) else 0) := by
    intro x
    by_cases hx : x i = s i
    · rw [if_pos hx]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [if_pos]
      intro hj; subst hj; exact hx
    · rw [if_neg hx]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
  simp_rw [key]
  rw [← Fintype.prod_sum (fun j b => if j = i → b = s j then m j b else 0)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, ∑ b, (if j = i → b = s j then m j b else 0) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji, hm1 j]
  rw [this, mul_one]
  simp

theorem p31_marg2 {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (m : ∀ i, β i → ℝ) (hm1 : ∀ i, ∑ b, m i b = 1) (i : ι) (g : β i → ℝ) :
    ∑ x : (∀ i, β i), (∏ j, m j (x j)) * g (x i) = ∑ y, m i y * g y := by
  by_cases hne : Nonempty (∀ i, β i)
  · obtain ⟨s0⟩ := hne
    have : ∀ x : (∀ i, β i), (∏ j, m j (x j)) * g (x i) =
        ∑ y, g y * (if x i = (Function.update s0 i y) i then ∏ j, m j (x j) else 0) := by
      intro x
      simp only [Function.update_self]
      rw [Finset.sum_eq_single (x i)]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, p31_marg m hm1 (Function.update s0 i y) i]
    simp [mul_comm]
  · -- some factor type is empty; then β i' empty for some i', contradiction with hm1
    exfalso
    apply hne
    have : ∀ j, Nonempty (β j) := by
      intro j
      by_contra hj
      rw [not_nonempty_iff] at hj
      have := hm1 j
      simp at this
    exact ⟨fun j => (this j).some⟩

theorem p31_prod_one {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] (m : ∀ i, β i → ℝ) (hm1 : ∀ i, ∑ b, m i b = 1) :
    ∑ x : (∀ i, β i), ∏ j, m j (x j) = 1 := by
  rw [← Fintype.prod_sum]; simp [hm1]

theorem p31_sup {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (c : ℝ) (F : ∀ i, β i → ℝ) :
    sSup (Set.range fun a : (∀ i, β i) => c + ∑ i, F i (a i)) =
      c + ∑ i, sSup (Set.range (F i)) := by
  have hmax : ∀ i, ∃ b, ∀ b', F i b' ≤ F i b := fun i => Finite.exists_max (F i)
  choose bstar hb using hmax
  have hs : ∀ i, sSup (Set.range (F i)) = F i (bstar i) := by
    intro i
    apply IsGreatest.csSup_eq
    refine ⟨⟨bstar i, rfl⟩, ?_⟩
    rintro _ ⟨b, rfl⟩; exact hb i b
  simp_rw [hs]
  apply IsGreatest.csSup_eq
  refine ⟨⟨bstar, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i (a i))
  linarith

instance p31_actNonempty {N T : ℕ} (M : Model N T) (t : ℕ) (i : Fin N)
    (s : Fin (M.stateSize i + 1)) (z : Signal M) : Nonempty (Action M t i s z) :=
  ⟨⟨0, (M.project i).zero_mem t s z⟩⟩

theorem p31_decomp {N T : ℕ} (M : Model N T) (lam : Multiplier M) :
    ∀ k t (h : History M t) (s : State M),
      lagrangianAux M lam k t h s = penaltyAux M lam k t h + ∑ i, projectAux M lam i k t h (s i) := by
  classical
  intro k
  induction k with
  | zero => intro t h s; simp [lagrangianAux, penaltyAux, projectAux]
  | succ k ih =>
    intro t h s
    simp only [lagrangianAux, penaltyAux, projectAux]
    have hfun : (fun a : Actions M t s (current M h) =>
        reward M t s (current M h) (actionVector M a) +
        lam t h * (M.budget t (current M h) - consumption M t s (current M h) (actionVector M a)) +
        nextExpectation M t h s (actionVector M a) (lagrangianAux M lam k (t+1))) =
        fun a => (lam t h * M.budget t (current M h) +
          ∑ z', M.signal t (current M h) z' * penaltyAux M lam k (t+1) (Fin.snoc h z')) +
          ∑ i, (fun i (b : Action M t i (s i) (current M h)) =>
            (M.project i).reward t (s i) (current M h) b.val - lam t h * M.consumption t i (s i) (current M h) b.val +
            ∑ z', ∑ s', M.signal t (current M h) z' *
              (M.project i).transition t (s i) (current M h) b.val s' *
                projectAux M lam i k (t+1) (Fin.snoc h z') s') i (a i) := by
      funext a
      have hne : nextExpectation M t h s (actionVector M a) (lagrangianAux M lam k (t+1)) =
          ∑ z', M.signal t (current M h) z' * penaltyAux M lam k (t+1) (Fin.snoc h z') +
          ∑ i, ∑ z', ∑ s', M.signal t (current M h) z' *
              (M.project i).transition t (s i) (current M h) (a i).val s' *
                projectAux M lam i k (t+1) (Fin.snoc h z') s' := by
        simp only [nextExpectation, transition, ih]
        conv_rhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z' _ => ?_)
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · have hp1 : ∑ s' : State M, ∏ i, ((M.project i).transition t (s i) (current M h)
              (actionVector M a i)).p (s' i) = 1 :=
            p31_prod_one (fun j b => ((M.project j).transition t (s j) (current M h)
              (actionVector M a j)).p b) (fun j => ((M.project j).transition _ _ _ _).p_sum)
          rw [← Finset.sum_mul, ← Finset.mul_sum, hp1]
          ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hm2 := p31_marg2 (fun j b => ((M.project j).transition t (s j) (current M h)
              (actionVector M a j)).p b) (fun j => ((M.project j).transition _ _ _ _).p_sum) i
            (fun y => projectAux M lam i k (t+1) (Fin.snoc h z') y)
          simp_rw [mul_assoc ((M.signal t (current M h)).p z')]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hm2]
      rw [hne]
      simp only [reward, consumption, actionVector]
      rw [mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hfun]
    have key := @p31_sup (Fin N) _ _ (fun i => Action M t i (s i) (current M h)) _
      (fun i => p31_actNonempty M t i (s i) (current M h))
      (lam t h * M.budget t (current M h) +
          ∑ z', M.signal t (current M h) z' * penaltyAux M lam k (t+1) (Fin.snoc h z'))
      (fun i (b : Action M t i (s i) (current M h)) =>
            (M.project i).reward t (s i) (current M h) b.val - lam t h * M.consumption t i (s i) (current M h) b.val +
            ∑ z', ∑ s', M.signal t (current M h) z' *
              (M.project i).transition t (s i) (current M h) b.val s' *
                projectAux M lam i k (t+1) (Fin.snoc h z') s')
    exact key

theorem p31_weak {N T : ℕ} (M : Model N T) (lam : Multiplier M)
    (hlam : NonnegativeMultiplier M lam) :
    ∀ k t (h : History M t) (s : State M), t + k = T →
      optimalValueAux M k t h s ≤ lagrangianAux M lam k t h s := by
  classical
  intro k
  induction k with
  | zero => intro t h s _; simp [optimalValueAux, lagrangianAux]
  | succ k ih =>
    intro t h s hk
    simp only [optimalValueAux, lagrangianAux]
    set z := current M h
    have ht : t < T := by omega
    let a0 : Actions M t s z := fun i => ⟨0, (M.project i).zero_mem t (s i) z⟩
    apply csSup_le
    · refine ⟨_, a0, ?_, rfl⟩
      simp [FeasibleAction, consumption, a0, M.consumption_zero, M.budget_nonneg]
    · rintro v ⟨a, hfeas, rfl⟩
      refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩)
      have h1 : 0 ≤ lam t h * (M.budget t z - consumption M t s z (actionVector M a)) :=
        mul_nonneg (hlam t ht h) (by unfold FeasibleAction at hfeas; linarith)
      have h2 : nextExpectation M t h s (actionVector M a) (optimalValueAux M k (t+1)) ≤
          nextExpectation M t h s (actionVector M a) (lagrangianAux M lam k (t+1)) := by
        unfold nextExpectation
        refine Finset.sum_le_sum (fun z' _ => Finset.sum_le_sum (fun s' _ => ?_))
        apply mul_le_mul_of_nonneg_left (ih (t+1) _ _ (by omega))
        unfold transition
        exact mul_nonneg ((M.signal t z).p_nonneg _)
          (Finset.prod_nonneg (fun i _ => ((M.project i).transition _ _ _ _).p_nonneg _))
      linarith

theorem solution {N T : ℕ} (M : Model N T)
    (lam : Multiplier M) (hlam : NonnegativeMultiplier M lam) :
    (∀ t, t ≤ T → ∀ h s,
      optimalValue M t h s ≤ lagrangian M lam t h s ∧
      lagrangian M lam t h s = penalty M lam t h + ∑ i, projectValue M lam t h i (s i)) ∧
    (∀ t < T, ∀ h i s, projectValue M lam t h i s =
      sSup (Set.range fun a => localActionValue M lam (projectValue M lam) t h i s a)) ∧
    (∀ h i s, projectValue M lam T h i s = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h s
    exact ⟨p31_weak M lam hlam (T-t) t h s (by omega), p31_decomp M lam (T-t) t h s⟩
  · intro t ht h i s
    unfold projectValue
    obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by omega⟩
    have hk' : T - (t+1) = k := by omega
    rw [hk]
    simp only [projectAux, localActionValue, hk']
  · intro h i s
    simp [projectValue, projectAux]
