-- Prove2me | solution 1 for BlackBoxContracts.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:02:01.345208+00:00
-- url     : https://prove2.me/submissions/b7c9e8ea-0bcb-431a-acb3-9a161f18b7f7

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

set_option linter.unusedSectionVars false
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma others_union_own (M : Model ι T) (S : Finset T) (i : ι) :
    M.others S i ∪ M.own S i = S := by
  simp only [Model.others, Model.own]
  rw [Finset.union_comm]
  exact Finset.filter_union_filter_not_eq _ _

lemma sum_toReal_eq_one (D : PMF (Finset T)) : ∑ S, (D S).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top D a)]
  have : ∑ S, D S = 1 := by
    have h := D.tsum_coe
    rwa [tsum_fintype] at h
  simp [this]

lemma expect_pure (S0 : Finset T) (g : Finset T → ℝ) : expect (PMF.pure S0) g = g S0 := by
  unfold expect
  rw [Finset.sum_eq_single S0]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_add (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S + h S) = expect D g + expect D h := by
  unfold expect; rw [← Finset.sum_add_distrib]; congr 1; ext S; ring

lemma expect_sub (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S - h S) = expect D g - expect D h := by
  unfold expect; rw [← Finset.sum_sub_distrib]; congr 1; ext S; ring

lemma expect_mul_left (D : PMF (Finset T)) (a : ℝ) (g : Finset T → ℝ) :
    expect D (fun S => a * g S) = a * expect D g := by
  unfold expect; rw [Finset.mul_sum]; congr 1; ext S; ring

lemma expect_const (D : PMF (Finset T)) (a : ℝ) : expect D (fun _ => a) = a := by
  unfold expect; rw [← Finset.sum_mul, sum_toReal_eq_one]; ring

lemma expect_mono (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S ≤ h S) :
    expect D g ≤ expect D h := by
  unfold expect
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : D S = 0
  · simp [hS]
  · exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg

lemma expect_nonneg (D : PMF (Finset T)) (g : Finset T → ℝ) (hg : ∀ S, D S ≠ 0 → 0 ≤ g S) :
    0 ≤ expect D g := by
  have := expect_mono D (fun _ => 0) g hg
  rwa [expect_const] at this

lemma expect_congr (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S = h S) :
    expect D g = expect D h :=
  le_antisymm (expect_mono D g h fun S hS => (hgh S hS).le)
    (expect_mono D h g fun S hS => (hgh S hS).ge)

/-- the union of the support of `D` -/
noncomputable def supp (D : PMF (Finset T)) : Finset T :=
  (Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id

lemma subset_supp (D : PMF (Finset T)) (S : Finset T) (hS : D S ≠ 0) : S ⊆ supp D := by
  intro x hx
  unfold supp
  rw [Finset.mem_sup]
  exact ⟨S, by simp [hS], hx⟩

lemma mem_supp (D : PMF (Finset T)) (x : T) : x ∈ supp D ↔ ∃ S, D S ≠ 0 ∧ x ∈ S := by
  unfold supp
  rw [Finset.mem_sup]
  simp

lemma pne_pure_cce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCCE α (PMF.pure S) := by
  intro i X hX
  rw [expect_pure, expect_pure]
  exact h i X hX

lemma pne_pure_ce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCE α (PMF.pure S) := by
  intro i π hπ
  rw [expect_pure, expect_pure]
  apply h i
  apply hπ
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

lemma principalUtilD_pure (M : Model ι T) (α : ι → ℝ) (S : Finset T) :
    M.principalUtilD α (PMF.pure S) = M.principalUtil α S := by
  unfold Model.principalUtilD; rw [expect_pure]

lemma own_subset_actions (M : Model ι T) (S : Finset T) (i : ι) : M.own S i ⊆ M.actions i := by
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

end

lemma sSup_eq_of_cofinal (A B : Set ℝ) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) : sSup A = sSup B := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hB : B = ∅ := by
      ext b; constructor
      · intro hb; obtain ⟨a, ha, _⟩ := hBA b hb; simp [hA] at ha
      · intro hb; simp at hb
    simp [hA, hB]
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb, _⟩ := hAB a ha; exact ⟨b, hb⟩
  by_cases hbA : BddAbove A
  · have hbB : BddAbove B := by
      obtain ⟨u, hu⟩ := hbA
      exact ⟨u, fun b hb => by obtain ⟨a, ha, hba⟩ := hBA b hb; exact hba.trans (hu ha)⟩
    apply le_antisymm
    · apply csSup_le hA
      intro a ha; obtain ⟨b, hb, hab⟩ := hAB a ha
      exact hab.trans (le_csSup hbB hb)
    · apply csSup_le hB
      intro b hb; obtain ⟨a, ha, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hbA ha)
  · have hbB : ¬ BddAbove B := by
      rintro ⟨u, hu⟩
      exact hbA ⟨u, fun a ha => by obtain ⟨b, hb, hab⟩ := hAB a ha; exact hab.trans (hu hb)⟩
    rw [Real.sSup_of_not_bddAbove hbA, Real.sSup_of_not_bddAbove hbB]

end BBCAux
namespace BBCAux
open BlackBoxContracts

lemma supermod_set {T : Type*} [DecidableEq T] (f : Finset T → ℝ) (hsup : IsSupermodular f)
    (b1 b2 Z : Finset T) (h12 : b1 ⊆ b2) (hZ : Disjoint Z b2) :
    f (b1 ∪ Z) - f b1 ≤ f (b2 ∪ Z) - f b2 := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    have hd : Disjoint Z b2 := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hZ
    have hzb : z ∉ b2 ∪ Z := by
      simp only [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hZ (Finset.mem_insert_self _ _), hz⟩
    have h1 := hsup (b1 ∪ Z) (b2 ∪ Z) z (Finset.union_subset_union h12 le_rfl) hzb
    rw [Finset.union_insert, Finset.union_insert]; linarith [ih hd]

/-- the zero contract with the empty set is a PNE; utility 0 dominates negative-share cases -/
lemma neg_case {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (hf0 : IsNonneg f) (hfn : IsNormalized f)
    (hc : ∀ j, 0 ≤ c j) (α : ι → ℝ) (D : PMF (Finset T)) (hneg : 1 - ∑ i, α i < 0) :
    ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
      (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S' := by
  refine ⟨fun _ => 0, ∅, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro i X hX
    have h0 : (Model.additive owner f c).own ∅ i = ∅ := by ext x; simp [Model.own]
    rw [h0]
    simp only [Model.additive, zero_mul, Finset.sum_empty]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ X) => hc j)]
  · unfold Model.principalUtilD Model.principalUtil
    simp only [Model.additive]
    rw [expect_mul_left]
    have : 0 ≤ expect D f := expect_nonneg D f (fun S _ => hf0 S)
    have h2 : f ∅ = 0 := hfn
    simp only [Finset.sum_const_zero, sub_zero, one_mul, h2]
    nlinarith
end BBCAux

open BlackBoxContracts BBCAux

theorem solution {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (hbin : Function.Bijective owner)
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) :
    (∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → (Model.additive owner f c).IsCCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
        (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S') ∧
    sSup {u : ℝ | ∃ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α ∧
        (Model.additive owner f c).IsCCE α D ∧ u = (Model.additive owner f c).principalUtilD α D} =
      sSup {u : ℝ | ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧
        (Model.additive owner f c).IsPNE α S ∧ u = (Model.additive owner f c).principalUtil α S} := by
  set M := Model.additive owner f c with hM
  have part1 : ∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → M.IsCCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ M.IsPNE α' S' ∧
        M.principalUtilD α D ≤ M.principalUtil α' S' := by
    intro α D hα hD
    by_cases hneg : 1 - ∑ i, α i < 0
    · exact neg_case owner f c hf0 hfn hc α D hneg
    push Not at hneg
    set Ts := supp D with hTs
    let α' : ι → ℝ := fun i => if (M.own Ts i).Nonempty then α i else 0
    have hα'le : ∀ i, α' i ≤ α i := by
      intro i; simp only [α']; split_ifs
      · exact le_rfl
      · exact (hα i).1
    refine ⟨α', Ts, ?_, ?_, ?_⟩
    · intro i; simp only [α']; split_ifs
      · exact hα i
      · exact ⟨le_rfl, zero_le_one⟩
    · intro i X hX
      obtain ⟨j, hj⟩ := hbin.2 i
      have hact : ∀ x, x ∈ M.actions i ↔ x = j := by
        intro x
        simp only [hM, Model.actions, Model.additive, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx; exact hbin.1 (hx.trans hj.symm)
        · rintro rfl; exact hj
      have hown : ∀ S : Finset T, M.own S i = if j ∈ S then {j} else ∅ := by
        intro S; ext x
        simp only [hM, Model.own, Model.additive, Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hxi⟩
          have : x = j := hbin.1 (hxi.trans hj.symm)
          subst this; simp [hxS]
        · intro hx
          split_ifs at hx with hjS
          · simp at hx; subst hx; exact ⟨hjS, hj⟩
          · simp at hx
      have hcost : ∀ Y : Finset T, M.cost i Y = ∑ x ∈ Y, c x := fun Y => rfl
      have hXs : X = ∅ ∨ X = {j} := by
        rw [← Finset.subset_singleton_iff]
        intro x hx; simpa using (hact x).1 (hX hx)
      by_cases hjT : j ∈ Ts
      · have hownT : M.own Ts i = {j} := by rw [hown]; simp [hjT]
        have hα'i : α' i = α i := by simp [α', hownT]
        rcases hXs with rfl | rfl
        · -- key inequality
          rw [hα'i, others_union_own, hownT]
          simp only [Finset.union_empty, hcost, Finset.sum_empty, sub_zero, Finset.sum_singleton]
          show α i * f (M.others Ts i) ≤ α i * f Ts - c j
          set K := α i * (f Ts - f (M.others Ts i)) - c j with hK
          by_contra hcon
          have hKneg : K < 0 := by
            push Not at hcon; rw [hK, mul_sub]; linarith
          have hDi := hD i ∅ (Finset.empty_subset _)
          have hterm : ∀ S, D S ≠ 0 →
              (α i * M.f (M.others S i ∪ M.own S i) - M.cost i (M.own S i)) -
                (α i * M.f (M.others S i ∪ ∅) - M.cost i ∅) ≤ if j ∈ S then K else 0 := by
            intro S hS
            have hSsub : S ⊆ Ts := subset_supp D S hS
            rw [others_union_own]
            simp only [Finset.union_empty, hcost, Finset.sum_empty, sub_zero]
            by_cases hjS : j ∈ S
            · have hownS : M.own S i = {j} := by rw [hown]; simp [hjS]
              rw [if_pos hjS, hownS, Finset.sum_singleton]
              have hb : M.others S i ⊆ M.others Ts i := by
                intro x hx
                simp only [hM, Model.others, Model.additive, Finset.mem_filter] at hx ⊢
                exact ⟨hSsub hx.1, hx.2⟩
              have hdis : Disjoint ({j} : Finset T) (M.others Ts i) := by
                rw [Finset.disjoint_singleton_left]
                simp [hM, Model.others, Model.additive, hj]
              have hs := supermod_set f hsup _ _ {j} hb hdis
              have e1 : M.others S i ∪ {j} = S := by rw [← hownS]; exact others_union_own M S i
              have e2 : M.others Ts i ∪ {j} = Ts := by rw [← hownT]; exact others_union_own M Ts i
              rw [e1, e2] at hs
              have hfS : M.f S = f S := rfl
              have hfo : M.f (M.others S i) = f (M.others S i) := rfl
              rw [hfS, hfo, hK]
              have := mul_le_mul_of_nonneg_left hs (hα i).1
              rw [mul_sub, mul_sub] at this
              rw [mul_sub]; linarith
            · have hownS : M.own S i = ∅ := by rw [hown]; simp [hjS]
              have e1 : M.others S i = S := by
                have := others_union_own M S i; rw [hownS, Finset.union_empty] at this; exact this
              rw [if_neg hjS, hownS, e1]; simp
          have h1 := expect_mono D _ _ hterm
          rw [expect_sub] at h1
          have h2 : expect D (fun S => if j ∈ S then K else 0) =
              K * expect D (fun S => if j ∈ S then 1 else 0) := by
            rw [← expect_mul_left]; congr 1; ext S; split_ifs <;> simp
          obtain ⟨S0, hS0, hjS0⟩ := (mem_supp D j).1 hjT
          have hpos : 0 < expect D (fun S => if j ∈ S then (1:ℝ) else 0) := by
            unfold expect
            have hle := Finset.single_le_sum (f := fun S => (D S).toReal * (if j ∈ S then (1:ℝ) else 0))
              (fun S _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
              (Finset.mem_univ S0)
            have : 0 < (D S0).toReal := ENNReal.toReal_pos hS0 (PMF.apply_ne_top D S0)
            simp only [hjS0, if_true, mul_one] at hle
            linarith
          rw [h2] at h1
          have : K * expect D (fun S => if j ∈ S then (1:ℝ) else 0) < 0 := mul_neg_of_neg_of_pos hKneg hpos
          linarith
        · rw [← hownT]
      · have hownT : M.own Ts i = ∅ := by rw [hown]; simp [hjT]
        have hα'i : α' i = 0 := by simp [α', hownT]
        rw [hα'i, hownT]
        simp only [zero_mul, hcost, Finset.sum_empty, zero_sub, sub_zero]
        linarith [Finset.sum_nonneg (fun x (_ : x ∈ X) => hc x)]
    · unfold Model.principalUtilD Model.principalUtil
      rw [expect_mul_left]
      have h1 : expect D M.f ≤ M.f Ts := by
        have := expect_mono D M.f (fun _ => M.f Ts) (fun S hS => hmono _ _ (subset_supp D S hS))
        rwa [expect_const] at this
      have h2 : ∑ i, α' i ≤ ∑ i, α i := Finset.sum_le_sum (fun i _ => hα'le i)
      have h3 : 0 ≤ M.f Ts := hf0 _
      calc (1 - ∑ i, α i) * expect D M.f ≤ (1 - ∑ i, α i) * M.f Ts :=
            mul_le_mul_of_nonneg_left h1 hneg
        _ ≤ (1 - ∑ i, α' i) * M.f Ts := mul_le_mul_of_nonneg_right (by linarith) h3
  refine ⟨part1, ?_⟩
  apply sSup_eq_of_cofinal
  · rintro u ⟨α, D, hα, hD, rfl⟩
    obtain ⟨α', S', hα', hS', hle⟩ := part1 α D hα hD
    exact ⟨_, ⟨α', S', hα', hS', rfl⟩, hle⟩
  · rintro u ⟨α, S, hα, hS, rfl⟩
    exact ⟨_, ⟨α, PMF.pure S, hα, pne_pure_cce M α S hS, rfl⟩, by rw [principalUtilD_pure]⟩
