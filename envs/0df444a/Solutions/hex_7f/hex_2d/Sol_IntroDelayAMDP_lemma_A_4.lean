-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:14:18.417745+00:00
-- url     : https://prove2.me/submissions/769d1d32-793f-49cd-b37d-e7d394620253

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_c1.hex_63.Def_IntroDelayAMDP_accProb
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb

open MeasureTheory IntroDelayAMDP

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ m0) (h : ℕ) (hh : h < H)
    (πk πκ : Ω → St → A → ℝ)
    (hπk : ∀ s a, Measurable[𝒢] (fun ω => πk ω s a))
    (hπκ : ∀ s a, Measurable[𝒢] (fun ω => πκ ω s a))
    (hpk : ∀ ω, IsPolicy (πk ω)) (hpκ : ∀ ω, IsPolicy (πκ ω))
    (habs : ∀ ω s a, πκ ω s a = 0 → πk ω s a = 0)
    (τ : Ω → Fin (h + 1) → St × A) (hτ : ∀ t, MeasurableSet {ω | τ ω = t})
    (hlaw : ∀ t, μ[{ω | τ ω = t}.indicator (fun _ => (1 : ℝ)) | 𝒢] =ᵐ[μ]
      fun ω => trajProb L P (πκ ω) t)
    (Acc : Ω → ℝ) (hAcc01 : ∀ ω, Acc ω = 0 ∨ Acc ω = 1) (hAccm : Measurable Acc)
    (hα : ∀ ω, 0 ≤ accProb (πk ω) (πκ ω) (τ ω) ∧ accProb (πk ω) (πκ ω) (τ ω) ≤ 1)
    (hAcc : μ[Acc | 𝒢 ⊔ MeasurableSpace.comap τ (⊤ : MeasurableSpace (Fin (h + 1) → St × A))]
      =ᵐ[μ] fun ω => accProb (πk ω) (πκ ω) (τ ω))
    (f : Ω → (Fin (h + 1) → St × A) → ℝ) (hf : ∀ t, Measurable[𝒢] (fun ω => f ω t))
    (hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B) :
    μ[fun ω => Acc ω * f ω (τ ω) | 𝒢] =ᵐ[μ]
      fun ω => (1 / 2) * ∑ t, trajProb L P (πk ω) t * f ω t := by
  classical
  obtain ⟨B, hB⟩ := hfb
  have hτ0 : ∀ t, MeasurableSet[m0] {ω | τ ω = t} := fun t => h𝒢 _ (hτ t)
  have hAccm0 : Measurable[m0] Acc := hAccm.mono h𝒢 le_rfl
  set 𝒢' := 𝒢 ⊔ MeasurableSpace.comap τ (⊤ : MeasurableSpace (Fin (h + 1) → St × A)) with h𝒢'def
  have hτle : MeasurableSpace.comap τ (⊤ : MeasurableSpace (Fin (h + 1) → St × A)) ≤ m0 := by
    intro s (hs : MeasurableSet[MeasurableSpace.comap τ ⊤] s)
    show MeasurableSet[m0] _
    obtain ⟨S, -, rfl⟩ := hs
    have : τ ⁻¹' S = ⋃ t ∈ (S.toFinite.toFinset), {ω | τ ω = t} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ (fun t _ => hτ0 t)
  have h𝒢'le : 𝒢' ≤ m0 := sup_le h𝒢 hτle
  have h𝒢𝒢' : 𝒢 ≤ 𝒢' := le_sup_left
  have hτ' : ∀ t, MeasurableSet[𝒢'] {ω | τ ω = t} := by
    intro t
    apply le_sup_right (a := 𝒢)
    exact ⟨{t}, trivial, rfl⟩
  -- indicator of {τ = t}
  set I : (Fin (h + 1) → St × A) → Ω → ℝ := fun t => {ω | τ ω = t}.indicator (fun _ => (1 : ℝ))
  have hIm : ∀ t, StronglyMeasurable[𝒢'] (I t) := fun t =>
    (stronglyMeasurable_const.indicator (hτ' t))
  have hIm0 : ∀ t, Measurable[m0] (I t) := fun t => (measurable_const.indicator (hτ0 t))
  have hI01 : ∀ t ω, I t ω = 0 ∨ I t ω = 1 := by
    intro t ω; simp only [I, Set.indicator]; split_ifs <;> simp
  have hIabs : ∀ t ω, |I t ω| ≤ 1 := by
    intro t ω; rcases hI01 t ω with h | h <;> rw [h] <;> simp
  have hAccabs : ∀ ω, |Acc ω| ≤ 1 := by
    intro ω; rcases hAcc01 ω with h | h <;> rw [h] <;> simp
  have hfm0 : ∀ t, Measurable[m0] (fun ω => f ω t) := fun t => (hf t).mono h𝒢 le_rfl
  -- accProb at t is 𝒢-measurable
  have hαm : ∀ t : Fin (h + 1) → St × A, Measurable[𝒢] (fun ω => accProb (πk ω) (πκ ω) t) := by
    intro t
    unfold accProb
    exact measurable_const.mul (Finset.measurable_prod _ (fun i _ =>
      (hπk _ _).div (hπκ _ _)))
  have hbdd : ∀ (g : Ω → ℝ) (c : ℝ), Measurable[m0] g → (∀ ω, |g ω| ≤ c) → Integrable g μ := by
    intro g c hg hc
    exact Integrable.of_bound (C := c) hg.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun ω => by simpa [Real.norm_eq_abs] using hc ω))
  -- decomposition
  have hdecomp : (fun ω => Acc ω * f ω (τ ω)) = fun ω => ∑ t, I t ω * f ω t * Acc ω := by
    funext ω
    rw [Finset.sum_eq_single (τ ω)]
    · simp [I]; ring
    · intro t _ ht; simp [I, Ne.symm ht]
    · simp
  have hXint : ∀ t, Integrable (fun ω => I t ω * f ω t * Acc ω) μ := by
    intro t
    refine hbdd _ (1 * B * 1) (((hIm0 t).mul (hfm0 t)).mul hAccm0) (fun ω => ?_)
    rw [abs_mul, abs_mul]
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB ω t)
    exact mul_le_mul (mul_le_mul (hIabs t ω) (hB ω t) (abs_nonneg _) zero_le_one) (hAccabs ω)
      (abs_nonneg _) (by positivity)
  -- per-t computation
  have key : ∀ t, μ[fun ω => I t ω * f ω t * Acc ω | 𝒢] =ᵐ[μ]
      fun ω => (1 / 2) * (trajProb L P (πk ω) t * f ω t) := by
    intro t
    have h1 : μ[fun ω => I t ω * f ω t * Acc ω | 𝒢'] =ᵐ[μ]
        fun ω => I t ω * (f ω t * accProb (πk ω) (πκ ω) t) := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := 𝒢')
        (f := fun ω => I t ω * f ω t) (g := Acc)
        ((hIm t).mul ((hf t).mono h𝒢𝒢' le_rfl).stronglyMeasurable) (hXint t)
        (hbdd _ 1 hAccm0 hAccabs)
      refine hpull.trans ?_
      filter_upwards [hAcc] with ω hω
      simp only [Pi.mul_apply]
      rw [hω]
      by_cases ht : τ ω = t
      · rw [ht]; ring
      · simp [I, ht]
    have h2 : μ[fun ω => I t ω * (f ω t * accProb (πk ω) (πκ ω) t) | 𝒢] =ᵐ[μ]
        fun ω => (f ω t * accProb (πk ω) (πκ ω) t) * trajProb L P (πκ ω) t := by
      have hint : Integrable (fun ω => I t ω * (f ω t * accProb (πk ω) (πκ ω) t)) μ := by
        refine hbdd _ B ((hIm0 t).mul ((hfm0 t).mul ((hαm t).mono h𝒢 le_rfl))) (fun ω => ?_)
        by_cases ht : τ ω = t
        · have := hα ω; rw [ht] at this
          simp only [I, Set.indicator, Set.mem_ofPred_eq, ht, if_true, one_mul, abs_mul]
          have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB ω t)
          calc |f ω t| * |accProb (πk ω) (πκ ω) t| ≤ B * 1 :=
                mul_le_mul (hB ω t) (by rw [abs_le]; constructor <;> linarith [this.1, this.2])
                  (abs_nonneg _) hB0
            _ = B := by ring
        · simp only [I, Set.indicator, Set.mem_ofPred_eq, ht, if_false, zero_mul, abs_zero]
          exact le_trans (abs_nonneg _) (hB ω t)
      have hpull := condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := 𝒢)
        (f := I t) (g := fun ω => f ω t * accProb (πk ω) (πκ ω) t)
        (((hf t).mul (hαm t)).stronglyMeasurable)
        hint (hbdd _ 1 (hIm0 t) (hIabs t))
      have : (fun ω => I t ω * (f ω t * accProb (πk ω) (πκ ω) t)) =
          (I t * fun ω => f ω t * accProb (πk ω) (πκ ω) t) := rfl
      rw [this]
      refine hpull.trans ?_
      filter_upwards [hlaw t] with ω hω
      simp only [Pi.mul_apply]
      rw [show μ[I t | 𝒢] ω = μ[{ω | τ ω = t}.indicator (fun _ => (1 : ℝ)) | 𝒢] ω from rfl, hω]
      ring
    have hfinal : ∀ ω, (f ω t * accProb (πk ω) (πκ ω) t) * trajProb L P (πκ ω) t =
        (1 / 2) * (trajProb L P (πk ω) t * f ω t) := by
      intro ω
      unfold accProb trajProb
      by_cases hz : ∃ i, πκ ω (t i).1 (t i).2 = 0
      · obtain ⟨i, hi⟩ := hz
        have hk := habs ω _ _ hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (show πk ω (t i).1 (t i).2 / πκ ω (t i).1 (t i).2 = 0 by rw [hk, zero_div])]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, Finset.prod_eq_zero (Finset.mem_univ i) hk]
        simp
      · push Not at hz
        have : (∏ i, πk ω (t i).1 (t i).2 / πκ ω (t i).1 (t i).2) * ∏ i, πκ ω (t i).1 (t i).2
            = ∏ i, πk ω (t i).1 (t i).2 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun i _ => div_mul_cancel₀ _ (hz i))
        calc f ω t * (1 / 2 * ∏ i, πk ω (t i).1 (t i).2 / πκ ω (t i).1 (t i).2) *
              ((if (t 0).1 = L.s0 then 1 else 0) *
                (∏ i : Fin h, P (t i.castSucc).1 (t i.castSucc).2 (t i.succ).1) *
                  ∏ i, πκ ω (t i).1 (t i).2)
            = 1 / 2 * f ω t * ((if (t 0).1 = L.s0 then 1 else 0) *
                (∏ i : Fin h, P (t i.castSucc).1 (t i.castSucc).2 (t i.succ).1)) *
                ((∏ i, πk ω (t i).1 (t i).2 / πκ ω (t i).1 (t i).2) *
                  ∏ i, πκ ω (t i).1 (t i).2) := by ring
          _ = _ := by rw [this]; ring
    calc μ[fun ω => I t ω * f ω t * Acc ω | 𝒢]
        =ᵐ[μ] μ[μ[fun ω => I t ω * f ω t * Acc ω | 𝒢'] | 𝒢] :=
          (condExp_condExp_of_le h𝒢𝒢' h𝒢'le).symm
      _ =ᵐ[μ] μ[fun ω => I t ω * (f ω t * accProb (πk ω) (πκ ω) t) | 𝒢] := condExp_congr_ae h1
      _ =ᵐ[μ] _ := h2
      _ = _ := funext hfinal
  rw [hdecomp]
  have hsum := condExp_finsetSum (μ := μ) (m := 𝒢) (s := Finset.univ)
    (f := fun t => fun ω => I t ω * f ω t * Acc ω) (fun t _ => hXint t)
  have hsum' : (fun ω => ∑ t, I t ω * f ω t * Acc ω) =
      ∑ t ∈ Finset.univ, (fun t => fun ω => I t ω * f ω t * Acc ω) t := by
    funext ω; simp [Finset.sum_apply]
  rw [hsum']
  refine hsum.trans ?_
  have hall : ∀ᵐ ω ∂μ, ∀ t, μ[fun ω => I t ω * f ω t * Acc ω | 𝒢] ω =
      (1 / 2) * (trajProb L P (πk ω) t * f ω t) := ae_all_iff.2 (fun t => key t)
  filter_upwards [hall] with ω hω
  simp only [Finset.sum_apply, hω, Finset.mul_sum]
