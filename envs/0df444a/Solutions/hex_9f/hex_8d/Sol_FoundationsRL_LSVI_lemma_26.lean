-- Prove2me | solution 1 for FoundationsRL.LSVI.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:43:35.940759+00:00
-- url     : https://prove2.me/submissions/f389b8c2-c625-46c5-8ea0-6579c5665a0d

import Mathlib

open MeasureTheory ProbabilityTheory

universe u v w

lemma L26_tail {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} (Y : Fin T → Ω → ℝ) (hsub : ∀ i, HasSubgaussianMGF (Y i) 1 P)
    (hind : iIndepFun Y P) (a : Fin T → ℝ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hv : 0 < ∑ i, a i ^ 2) :
    P {ω | (∑ i, a i ^ 2) / 4 + 2 * ℓ ≤ ∑ i, a i * Y i ω} ≤
      ENNReal.ofReal (Real.exp (-ℓ)) := by
  have hind' : iIndepFun (fun i ω => a i * Y i ω) P :=
    hind.comp (fun i r => a i * r) (fun i => measurable_const.mul measurable_id)
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin T)),
      HasSubgaussianMGF (fun ω => a i * Y i ω) (Real.toNNReal (a i ^ 2)) P := by
    intro i _
    have := (hsub i).const_mul (a i)
    convert this using 1
    ext; rw [Real.coe_toNNReal _ (sq_nonneg (a i))]; change a i ^ 2 = a i ^ 2 * 1; ring
  set v := ∑ i, a i ^ 2 with hvdef
  have hε : 0 ≤ v / 4 + 2 * ℓ := by positivity
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hs hε
  simp only [NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _)] at h
  rw [← hvdef] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ?_
  apply Real.exp_le_exp.2
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (v / 4 - 2 * ℓ)]

theorem solution :
    ∃ C : ℝ, ∀ {Ω : Type u} {X : Type v} {G : Type w} [MeasurableSpace Ω] [Fintype G]
      (P : Measure Ω) [IsProbabilityMeasure P] (T : ℕ) (x : Fin T → X) (F : Finset (X → ℝ))
      (f : G → X → ℝ) (y : G → Fin T → Ω → ℝ) (fhat : G → Ω → X → ℝ) (δ : ℝ),
      (∀ g, f g ∈ F) →
      (∀ g i, HasSubgaussianMGF (fun ω => y g i ω - f g (x i)) 1 P) →
      (∀ g, iIndepFun (fun i => y g i) P) →
      (∀ g ω, fhat g ω ∈ F) →
      (∀ g ω, ∀ f' ∈ F,
        ∑ i, (y g i ω - fhat g ω (x i)) ^ 2 ≤ ∑ i, (y g i ω - f' (x i)) ^ 2) →
      0 < δ →
      P {ω | ∃ g, C * Real.log ((F.card : ℝ) * Fintype.card G / δ) <
          ∑ i, (fhat g ω (x i) - f g (x i)) ^ 2} ≤ ENNReal.ofReal δ := by
  refine ⟨8, ?_⟩
  intro Ω X G _ _ P _ T x F f y fhat δ hfF hsub hind hfhat hmin hδ
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (by rw [ENNReal.one_le_ofReal]; exact hδ1)
  rcases isEmpty_or_nonempty G with hG | hG
  · have : {ω | ∃ g : G, 8 * Real.log ((F.card : ℝ) * Fintype.card G / δ) <
          ∑ i, (fhat g ω (x i) - f g (x i)) ^ 2} = ∅ := by
      ext ω; simp
    rw [this]; simp
  obtain ⟨g0⟩ := hG
  set N : ℝ := (F.card : ℝ) * Fintype.card G with hN
  have hFc : 1 ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨f g0, hfF g0⟩
  have hGc : 1 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨g0⟩)
  have hN1 : 1 ≤ N := by nlinarith
  have hNpos : 0 < N := by linarith
  set ℓ := Real.log (N / δ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hexp : Real.exp (-ℓ) = δ / N := by
    rw [Real.exp_neg, hℓ, Real.exp_log (by positivity)]; field_simp

  let Z : G → (X → ℝ) → Ω → ℝ := fun g f' ω =>
    ∑ i, (f' (x i) - f g (x i)) * (y g i ω - f g (x i))
  let vv : G → (X → ℝ) → ℝ := fun g f' => ∑ i, (f' (x i) - f g (x i)) ^ 2
  have hsub' : {ω | ∃ g, 8 * ℓ < ∑ i, (fhat g ω (x i) - f g (x i)) ^ 2} ⊆
      ⋃ g, ⋃ f' ∈ F.filter (fun f' => 0 < vv g f'),
        {ω | vv g f' / 4 + 2 * ℓ ≤ Z g f' ω} := by
    intro ω hω
    obtain ⟨g, hg⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, exists_prop]
    refine ⟨g, fhat g ω, ⟨hfhat g ω, ?_⟩, ?_⟩
    · show 0 < ∑ i, (fhat g ω (x i) - f g (x i)) ^ 2
      linarith
    · have hb := hmin g ω (f g) (hfF g)
      have hexpand : ∑ i, (y g i ω - fhat g ω (x i)) ^ 2 =
          ∑ i, (y g i ω - f g (x i)) ^ 2 - 2 * Z g (fhat g ω) ω + vv g (fhat g ω) := by
        simp only [Z, vv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hv8 : 8 * ℓ < vv g (fhat g ω) := hg
      rw [hexpand] at hb
      linarith
  calc P {ω | ∃ g, 8 * Real.log ((F.card : ℝ) * Fintype.card G / δ) <
          ∑ i, (fhat g ω (x i) - f g (x i)) ^ 2}
      ≤ P (⋃ g, ⋃ f' ∈ F.filter (fun f' => 0 < vv g f'),
        {ω | vv g f' / 4 + 2 * ℓ ≤ Z g f' ω}) := measure_mono hsub'
    _ ≤ ∑ g, P (⋃ f' ∈ F.filter (fun f' => 0 < vv g f'),
        {ω | vv g f' / 4 + 2 * ℓ ≤ Z g f' ω}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ g : G, ∑ f' ∈ F.filter (fun f' => 0 < vv g f'),
        P {ω | vv g f' / 4 + 2 * ℓ ≤ Z g f' ω} :=
          Finset.sum_le_sum fun g _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ g : G, ∑ f' ∈ F, ENNReal.ofReal (δ / N) := by
          apply Finset.sum_le_sum; intro g _
          refine (Finset.sum_le_sum ?_).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ F))
          intro f' hf'
          rw [Finset.mem_filter] at hf'
          rw [← hexp]
          exact L26_tail P (fun i ω => y g i ω - f g (x i)) (fun i => hsub g i)
            ((hind g).comp (fun i r => r - f g (x i)) (fun i => measurable_id.sub_const _))
            (fun i => f' (x i) - f g (x i)) ℓ hℓ0 hf'.2
    _ = ENNReal.ofReal δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hN]; field_simp
