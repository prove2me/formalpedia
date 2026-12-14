-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.small_fixed_core
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:43:16.979473+00:00
-- url     : https://prove2.me/submissions/e5e51129-435b-426e-a3f4-b375d22956d1

import Definitions.hex_9d.hex_d8.Def_RandomStreamCI_CodeIntersection_Probability

noncomputable section

open RandomStreamCI.CodeIntersection

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace P2M_46d04933

lemma sum_univ_congr_inst {α : Type*} (i1 i2 : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i1) f = @Finset.sum α ℝ _ (@Finset.univ α i2) f := by
  rw [Subsingleton.elim i1 i2]

lemma eventMass_congr {α : Type*} (i1 i2 : Fintype α) (f : α → ℝ) (E1 E2 : α → Prop)
    (h : ∀ x, E1 x ↔ E2 x) : @eventMass α i1 f E1 = @eventMass α i2 f E2 := by
  have e : i1 = i2 := Subsingleton.elim _ _
  subst e
  have : E1 = E2 := funext fun x => propext (h x)
  subst this
  rfl

lemma eventMass_pos {α : Type*} {inst : Fintype α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (E : α → Prop) (x₀ : α) (hx₀ : E x₀) (hpos : 0 < f x₀) : 0 < eventMass f E := by
  unfold eventMass
  refine lt_of_lt_of_le hpos ?_
  have h : (if E x₀ then f x₀ else 0) ≤ ∑ x, (if E x then f x else 0) :=
    Finset.single_le_sum (f := fun x => if E x then f x else 0)
      (fun x _ => by
        split_ifs
        · exact hf x
        · exact le_refl 0) (Finset.mem_univ x₀)
  rw [if_pos hx₀] at h
  exact h

lemma sum_conditioned {α : Type*} {i1 i2 i3 : Fintype α} (f : α → ℝ) (E : α → Prop)
    (hM : @eventMass α i3 f E ≠ 0) :
    @Finset.sum α ℝ _ (@Finset.univ α i1) (fun x => @conditioned α i2 f E x) = 1 := by
  have e1 : i1 = i3 := Subsingleton.elim _ _
  have e2 : i2 = i3 := Subsingleton.elim _ _
  subst e1
  subst e2
  unfold conditioned
  have : ∀ x, (if E x then f x / eventMass f E else 0) =
      (if E x then f x else 0) / eventMass f E := by
    intro x; split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_div]
  exact div_self hM

lemma sum_marginal {J : Type*} [Fintype J] (q : (J → Bool) → ℝ) (I : Finset J)
    {i1 : Fintype (I → Bool)} (i2 : Fintype (J → Bool)) :
    @Finset.sum (I → Bool) ℝ _ (@Finset.univ _ i1) (fun y => marginal q I y) =
    @Finset.sum (J → Bool) ℝ _ (@Finset.univ _ i2) q := by
  unfold marginal eventMass
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_univ_congr_inst _ i2 q)
  intro x _
  dsimp only
  rw [Finset.sum_eq_single (fun i : I => x i)]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma minEntropy_le_log_card {α : Type*} {inst : Fintype α} (m : α → ℝ)
    (hsum : ∑ y, m y = 1) : minEntropy m ≤ log₂ (Fintype.card α) := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨y0, _⟩ := id hne
  haveI : Nonempty α := ⟨y0⟩
  have hN : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => 1 / (Fintype.card α : ℝ)) (g := m) (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum,
        mul_one_div_cancel (ne_of_gt hN)]))
  have hmy : 0 < m y := lt_of_lt_of_le (by positivity) hy
  have h1 : minEntropy m ≤ log₂ (1 / m y) := by
    unfold minEntropy
    apply csInf_le
    · apply Set.Finite.bddBelow
      apply (Set.finite_range (fun z => log₂ (1 / m z))).subset
      rintro h ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩
    · exact ⟨y, hmy, rfl⟩
  have h2 : log₂ (1 / m y) ≤ log₂ (Fintype.card α) := by
    unfold log₂
    apply Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hmy)
    exact (one_div_le hmy hN).mpr hy
  linarith

lemma log_card_compl {J : Type} [Fintype J] [DecidableEq J] (I : Finset J)
    {inst : Fintype (↥Iᶜ → Bool)} :
    log₂ (@Fintype.card (↥Iᶜ → Bool) inst) = (Fintype.card J : ℝ) - I.card := by
  rw [@Fintype.card_eq_nat_card _ inst, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl]
  unfold log₂
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub (Finset.card_le_univ I)]

end P2M_46d04933

open P2M_46d04933 in
theorem solution {J : Type} [Fintype J] [DecidableEq J]
    (p : PMF (J → Bool)) (γ η D : ℝ)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hη1 : η < 1) (hD : 0 ≤ D)
    (hentropy : (Fintype.card J : ℝ) - D ≤ minEntropy (weights p))
    (P : PartitionData J) (hP : IsRestoringPartition (weights p) γ P) :
    ∃ core : Finset (Fin P.r),
      (∀ j ∈ core, ((P.fixed j).card : ℝ) ≤ (D + log₂ (1 / η)) / (1 - γ)) ∧
      eventMass (weights p) (fun x => ∃ j : Fin P.r, j ∉ core ∧ x ∈ P.part j) < η := by
  have hw : ∀ x, 0 ≤ weights p x := fun x => ENNReal.toReal_nonneg
  have h1γ : 0 < 1 - γ := by linarith
  have tail_lt : ∀ j : Fin P.r, (D + log₂ (1 / η)) / (1 - γ) < ((P.fixed j).card : ℝ) →
      tailMass (weights p) P j < η := by
    intro j hj
    obtain ⟨_, _, hineq⟩ := hP.2.2.2 j
    obtain ⟨x₀, hx₀⟩ := hP.2.1 j
    have hpos₀ : 0 < weights p x₀ := hP.2.2.1 j x₀ hx₀
    have htail : 0 < tailMass (weights p) P j := by
      unfold tailMass
      exact eventMass_pos _ hw _ x₀ ⟨j, le_refl j, hx₀⟩ hpos₀
    have hM : eventMass (weights p) (fun x => x ∈ P.part j) ≠ 0 :=
      ne_of_gt (eventMass_pos _ hw _ x₀ hx₀ hpos₀)
    have hA : minEntropy (weights p) - γ * ((P.fixed j).card : ℝ) +
        log₂ (tailMass (weights p) P j) ≤ (Fintype.card J : ℝ) - (P.fixed j).card := by
      refine le_trans hineq (le_trans (minEntropy_le_log_card _ ?_) (le_of_eq (log_card_compl _)))
      rw [sum_marginal _ _ inferInstance]
      exact sum_conditioned _ _ hM
    have hB : D + log₂ (1 / η) < (1 - γ) * (P.fixed j).card := by
      rw [div_lt_iff₀ h1γ] at hj; linarith [mul_comm ((P.fixed j).card : ℝ) (1 - γ)]
    have hinv : log₂ (1 / η) = - log₂ η := by
      unfold log₂; rw [one_div, Real.logb_inv]
    have hlt : log₂ (tailMass (weights p) P j) < log₂ η := by
      linarith
    exact (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) htail hη).mp hlt
  by_cases hS : ∃ j : Fin P.r, (D + log₂ (1 / η)) / (1 - γ) < ((P.fixed j).card : ℝ)
  · let S := Finset.univ.filter
      (fun j : Fin P.r => (D + log₂ (1 / η)) / (1 - γ) < ((P.fixed j).card : ℝ))
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hS
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j₀, hj₀S, hmin⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
      ⟨S.min' hSne, S.min'_mem hSne, fun j hj => S.min'_le j hj⟩
    have hj₀ : (D + log₂ (1 / η)) / (1 - γ) < ((P.fixed j₀).card : ℝ) :=
      (Finset.mem_filter.mp hj₀S).2
    refine ⟨Finset.univ.filter (fun j => j < j₀), ?_, ?_⟩
    · intro j hj
      have hjlt : j < j₀ := (Finset.mem_filter.mp hj).2
      by_contra hcon
      push_neg at hcon
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩
      exact absurd (hmin j hjS) (not_le.mpr hjlt)
    · have heq : eventMass (weights p)
          (fun x => ∃ j : Fin P.r, j ∉ Finset.univ.filter (fun j => j < j₀) ∧ x ∈ P.part j) =
          tailMass (weights p) P j₀ := by
        unfold tailMass
        apply eventMass_congr
        intro x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [heq]
      exact tail_lt j₀ hj₀
  · push_neg at hS
    refine ⟨Finset.univ, fun j _ => hS j, ?_⟩
    have : eventMass (weights p)
        (fun x => ∃ j : Fin P.r, j ∉ (Finset.univ : Finset (Fin P.r)) ∧ x ∈ P.part j) = 0 := by
      unfold eventMass
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨j, hj, _⟩
      exact hj (Finset.mem_univ j)
    rw [this]; exact hη
