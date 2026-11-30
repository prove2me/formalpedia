-- Prove2me | solution 1 for CorreaThreshold.Tight.reduce_to_kRule
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T14:14:06.304898+00:00
-- url     : https://prove2.me/submissions/c323065d-af31-4058-a8d4-c3ec9b912c57

import Mathlib
import Definitions.hex_05.hex_a7.Def_CorreaThreshold_Tight_Setting

open CorreaThreshold.Tight SamuelCahnProphet.IID MeasureTheory
open scoped ENNReal

noncomputable section

private theorem kRuleRed_hi_gt_one (n : ℕ) (hn : 2 ≤ n) : 1 < hi n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (lt_div_iff₀ (sub_pos.mpr Real.exp_one_gt_two)).2 (by
    linarith [Real.exp_one_lt_three])

/-- Averages increase when adding elements equal to an upper bound. -/
private theorem kRuleRed_avg_mono {ι : Type*} [DecidableEq ι] (A B : Finset ι) (x : ι → ℝ)
    (h : ℝ) (hAB : A ⊆ B) (hx0 : ∀ i ∈ B, 0 ≤ x i) (hxA : ∀ i ∈ A, x i ≤ h)
    (hxB : ∀ i ∈ B, i ∉ A → x i = h) :
    (∑ i ∈ A, x i) / (A.card : ℝ) ≤ (∑ i ∈ B, x i) / (B.card : ℝ) := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero]
    exact div_nonneg (Finset.sum_nonneg hx0) (Nat.cast_nonneg _)
  · have hsum : ∑ i ∈ B, x i = ∑ i ∈ A, x i + (B \ A).card * h := by
      rw [← Finset.sum_sdiff hAB, add_comm]
      congr 1
      rw [Finset.sum_congr rfl (fun i hi => hxB i (Finset.mem_sdiff.mp hi).1
        (Finset.mem_sdiff.mp hi).2)]
      simp
    have hcard : (B.card : ℝ) = (B \ A).card + A.card := by
      rw [← Finset.card_sdiff_add_card_eq_card hAB]
      push_cast; ring
    have hs : ∑ i ∈ A, x i ≤ A.card * h := by
      have := Finset.sum_le_card_nsmul A x h hxA
      simpa [nsmul_eq_mul] using this
    have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hd : (0 : ℝ) ≤ (B \ A).card := Nat.cast_nonneg _
    rw [hsum, hcard, div_le_div_iff₀ ha (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hs hd]

/-- Pointwise permutation invariance of `ratioS`. -/
private theorem kRuleRed_ratioS_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Fin m → ENNReal)
    (x : Fin m → ℝ) : ratioS τ (fun j => x (σ.symm j)) = ratioS (τ ∘ σ) x := by
  classical
  unfold ratioS
  dsimp only
  have hacc : (Finset.univ.filter (fun j => τ j < ENNReal.ofReal (x (σ.symm j)))) =
      (Finset.univ.filter (fun i => (τ ∘ σ) i < ENNReal.ofReal (x i))).map σ.toEmbedding := by
    ext j
    simp [Finset.mem_map_equiv]
  rw [hacc, Finset.sum_map, Finset.card_map]
  simp

private theorem kRuleRed_value_perm (μ : Measure ℝ) [SigmaFinite μ] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (τ : Fin m → ENNReal) :
    ∫⁻ x, ENNReal.ofReal (ratioS (τ ∘ σ) x) ∂(Measure.pi (fun _ : Fin m => μ)) =
      ∫⁻ x, ENNReal.ofReal (ratioS τ x) ∂(Measure.pi (fun _ : Fin m => μ)) := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin m => ℝ)
    (fun _ : Fin m => μ) σ
  have key := hmp.lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ).measurableEmbedding
    (fun y => ENNReal.ofReal (ratioS τ y))
  rw [← key]
  apply lintegral_congr
  intro x
  have hx : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ) x = fun j => x (σ.symm j) := by
    funext j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [hx, kRuleRed_ratioS_perm σ τ x]

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∀ τ : Fin (n ^ 2) → ENNReal, ∃ k : ℕ, k ≤ n ^ 2 ∧
      CorreaThreshold.Tight.value n τ ≤
        CorreaThreshold.Tight.value n (CorreaThreshold.Tight.kRule n k) := by
  classical
  intro τ
  have H1 := kRuleRed_hi_gt_one n hn
  have H0 : hi n ≠ 0 := by linarith
  -- support of the law
  have hμC : ∀ᵐ a ∂(lawN n), a = 0 ∨ a = 1 ∨ a = hi n := by
    apply ae_iff.2
    unfold lawN
    simp [Measure.dirac_apply, Set.indicator]
  have : IsFiniteMeasure (lawN n) := ⟨by unfold lawN; simp [ENNReal.add_lt_top]⟩
  have hsupp : ∀ᵐ x ∂(iidLaw (lawN n) (n ^ 2)), ∀ i, x i = 0 ∨ x i = 1 ∨ x i = hi n := by
    apply ae_all_iff.2
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n ^ 2) => lawN n) (i := i) hμC
  -- the rounded threshold vector
  let τ' : Fin (n ^ 2) → ENNReal := fun i => if τ i < 1 then 0 else 1
  have hτ'le : ∀ i, τ' i ≤ 1 := fun i => by
    dsimp [τ']; split_ifs <;> simp
  have hhi : (1 : ENNReal) < ENNReal.ofReal (hi n) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 H1
  have hstep : value n τ ≤ value n τ' := by
    unfold value
    apply lintegral_mono_ae
    filter_upwards [hsupp] with x hx
    apply ENNReal.ofReal_le_ofReal
    unfold ratioS
    dsimp only
    apply kRuleRed_avg_mono _ _ x (hi n)
    · intro i hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases hx i with h | h | h
      · rw [h] at hi'; simp at hi'
      · rw [h] at hi' ⊢
        simp only [ENNReal.ofReal_one] at hi' ⊢
        simp [τ', hi']
      · rw [h]
        exact lt_of_le_of_lt (hτ'le i) hhi
    · intro i _
      rcases hx i with h | h | h <;> rw [h] <;> linarith
    · intro i _
      rcases hx i with h | h | h <;> rw [h] <;> linarith
    · intro i hiB hiA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiB hiA
      rcases hx i with h | h | h
      · rw [h] at hiB; simp at hiB
      · exfalso
        rw [h] at hiB hiA
        simp only [ENNReal.ofReal_one] at hiB hiA
        by_cases ht : τ i < 1
        · exact hiA ht
        · simp [τ', ht] at hiB
      · exact h
  -- the permutation
  let p : Fin (n ^ 2) → Prop := fun i => τ i < 1
  let k := Fintype.card {i // p i}
  have hk : k ≤ n ^ 2 := by
    have := Fintype.card_subtype_le p
    simpa using this
  have hcard1 : Fintype.card {i : Fin (n ^ 2) // (i : ℕ) < k} = Fintype.card {i // p i} :=
    Fintype.card_fin_lt_of_le hk
  have hcard2 : Fintype.card {i : Fin (n ^ 2) // ¬ (i : ℕ) < k} =
      Fintype.card {i // ¬ p i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard1]
  let e1 := Fintype.equivOfCardEq hcard1
  let e2 := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin (n ^ 2)) := Equiv.subtypeCongr e1 e2
  have hσ : τ' ∘ σ = kRule n k := by
    funext i
    simp only [Function.comp_apply, kRule]
    by_cases hi : (i : ℕ) < k
    · have : σ i = (e1 ⟨i, hi⟩ : Fin (n ^ 2)) := by
        simp [σ, Equiv.subtypeCongr, hi]
      rw [this, if_pos hi]
      have hp := (e1 ⟨i, hi⟩).2
      simp only [τ']
      rw [if_pos hp]
    · have : σ i = (e2 ⟨i, hi⟩ : Fin (n ^ 2)) := by
        simp [σ, Equiv.subtypeCongr, hi]
      rw [this, if_neg hi]
      have hp := (e2 ⟨i, hi⟩).2
      simp only [τ']
      rw [if_neg hp]
  refine ⟨k, hk, ?_⟩
  refine hstep.trans (le_of_eq ?_)
  rw [← hσ]
  unfold value iidLaw
  exact (kRuleRed_value_perm (lawN n) σ τ').symm

end
