-- Prove2me | solution 1 for NonadaptiveSFT.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:20:07.412335+00:00
-- url     : https://prove2.me/submissions/e61a8e75-de08-4e68-9b83-d3a666f38e7f

import Mathlib

section
open MeasureTheory ProbabilityTheory

namespace NonadaptiveSFT.Dev.Lemma6

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

def S (Z : ℕ → Ω → ℝ) (lam : ℝ) (j : ℕ) : Set Ω := {ω | ∀ i < j, Z i ω < lam}

lemma S_meas (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (hadapt : Adapted ℱ Z) (lam : ℝ) (j : ℕ) :
    MeasurableSet[ℱ j] (S Z lam (j + 1)) := by
  have : S Z lam (j + 1) = ⋂ i ∈ Finset.range (j + 1), {ω | Z i ω < lam} := by
    ext ω; simp [S, Nat.lt_succ_iff]
  rw [this]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : Measurable[ℱ j] (Z i) :=
    (hadapt i).mono (ℱ.mono hij) le_rfl
  exact h1 measurableSet_Iio

lemma S_meas' (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (hadapt : Adapted ℱ Z) (lam : ℝ) (j : ℕ) :
    MeasurableSet (S Z lam j) := by
  cases j with
  | zero => simp [S]
  | succ j => exact ℱ.le j _ (S_meas ℱ Z hadapt lam j)

lemma key {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (r : ℕ) (hadapt : Adapted ℱ Z)
    (hnonneg : ∀ j ω, 0 ≤ Z j ω) (hint : ∀ j, Integrable (Z j) μ)
    (hsuper : ∀ j < r, μ[Z (j + 1) | ℱ j] ≤ᵐ[μ] Z j) (lam : ℝ) (hlam : 0 < lam) :
    ∀ m ≤ r, lam * μ.real (S Z lam m)ᶜ + ∫ ω in S Z lam m, Z m ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
  intro m
  induction m with
  | zero => intro _; simp [S]
  | succ j ih =>
    intro hj
    have hjr : j < r := hj
    have ih := ih hjr.le
    have hSj := S_meas' ℱ Z hadapt lam j
    have hSj1 := S_meas' ℱ Z hadapt lam (j + 1)
    have hZj : Measurable (Z j) := (hadapt j).mono (ℱ.le j) le_rfl
    set H : Set Ω := S Z lam j ∩ {ω | lam ≤ Z j ω} with hH
    have hHm : MeasurableSet H := hSj.inter (measurableSet_le measurable_const hZj)
    have hsplit : S Z lam j = H ∪ S Z lam (j + 1) := by
      ext ω
      simp only [hH, S, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hc : lam ≤ Z j ω
        · exact Or.inl ⟨h, hc⟩
        · refine Or.inr (fun i hi => ?_)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
          · exact h i h'
          · subst h'; exact not_le.mp hc
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hdisj : Disjoint H (S Z lam (j + 1)) := by
      rw [Set.disjoint_left]
      rintro ω ⟨_, hc⟩ h2
      exact absurd (h2 j (Nat.lt_succ_self j)) (not_lt.mpr hc)
    have hcompl : (S Z lam (j + 1))ᶜ = (S Z lam j)ᶜ ∪ H := by
      ext ω
      have hs := Set.ext_iff.mp hsplit ω
      rw [Set.mem_union] at hs
      have hd : ω ∈ H → ω ∉ S Z lam (j + 1) := fun h h' => hdisj.le_bot ⟨h, h'⟩
      have hHS : ω ∈ H → ω ∈ S Z lam j := fun h => h.1
      simp only [Set.mem_union, Set.mem_compl_iff]
      tauto
    have hdisj2 : Disjoint (S Z lam j)ᶜ H := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h1 h2.1
    have hmeasR : μ.real (S Z lam (j + 1))ᶜ = μ.real (S Z lam j)ᶜ + μ.real H := by
      rw [hcompl]; exact measureReal_union hdisj2 hHm
    have hint1 : ∫ ω in S Z lam j, Z j ω ∂μ
        = ∫ ω in H, Z j ω ∂μ + ∫ ω in S Z lam (j + 1), Z j ω ∂μ := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj hSj1 (hint j).integrableOn (hint j).integrableOn
    have hH1 : lam * μ.real H ≤ ∫ ω in H, Z j ω ∂μ := by
      have : ∫ ω in H, lam ∂μ ≤ ∫ ω in H, Z j ω ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn (hint j).integrableOn hHm
          (fun ω hω => hω.2)
      simpa [mul_comm, Measure.real] using this
    have hH2 : ∫ ω in S Z lam (j + 1), Z (j + 1) ω ∂μ ≤ ∫ ω in S Z lam (j + 1), Z j ω ∂μ := by
      have e := setIntegral_condExp (ℱ.le j) (hint (j + 1)) (S_meas ℱ Z hadapt lam j)
      rw [← e]
      exact setIntegral_mono_ae integrable_condExp.integrableOn (hint j).integrableOn
        (hsuper j hjr)
    rw [hmeasR]
    nlinarith

lemma final {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (r : ℕ) (hadapt : Adapted ℱ Z)
    (hnonneg : ∀ j ω, 0 ≤ Z j ω) (hint : ∀ j, Integrable (Z j) μ)
    (hsuper : ∀ j < r, μ[Z (j + 1) | ℱ j] ≤ᵐ[μ] Z j) (lam : ℝ) (hlam : 0 < lam) :
    lam * (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ ∫ ω, Z 0 ω ∂μ := by
  have k := key ℱ Z r hadapt hnonneg hint hsuper lam hlam r le_rfl
  have hSr := S_meas' ℱ Z hadapt lam r
  have hZr : Measurable (Z r) := (hadapt r).mono (ℱ.le r) le_rfl
  set H : Set Ω := S Z lam r ∩ {ω | lam ≤ Z r ω} with hH
  have hHm : MeasurableSet H := hSr.inter (measurableSet_le measurable_const hZr)
  have hE : {ω | ∃ j ≤ r, lam ≤ Z j ω} = (S Z lam r)ᶜ ∪ H := by
    ext ω
    simp only [hH, S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, hj, hl⟩
      by_cases h : ∀ i < r, Z i ω < lam
      · rcases Nat.lt_or_ge j r with h' | h'
        · exact absurd (h j h') (not_lt.mpr hl)
        · have : j = r := le_antisymm hj h'
          subst this; exact Or.inr ⟨h, hl⟩
      · exact Or.inl h
    · rintro (h | ⟨_, hl⟩)
      · push_neg at h
        obtain ⟨i, hi, hl⟩ := h
        exact ⟨i, hi.le, hl⟩
      · exact ⟨r, le_rfl, hl⟩
  have hdisj : Disjoint (S Z lam r)ᶜ H := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h1 h2.1
  have hmeasR : (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal = μ.real (S Z lam r)ᶜ + μ.real H := by
    rw [hE]; exact measureReal_union hdisj hHm
  have hH1 : lam * μ.real H ≤ ∫ ω in H, Z r ω ∂μ := by
    have : ∫ ω in H, lam ∂μ ≤ ∫ ω in H, Z r ω ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn (hint r).integrableOn hHm
        (fun ω hω => hω.2)
    simpa [mul_comm, Measure.real] using this
  have hH2 : ∫ ω in H, Z r ω ∂μ ≤ ∫ ω in S Z lam r, Z r ω ∂μ :=
    setIntegral_mono_set (hint r).integrableOn
      (Filter.Eventually.of_forall (fun ω => hnonneg r ω))
      (Filter.Eventually.of_forall (fun ω (h : ω ∈ H) => h.1))
  rw [hmeasR]
  nlinarith

end NonadaptiveSFT.Dev.Lemma6

namespace NonadaptiveSFT

theorem chk_lemma_6 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (r : ℕ) (hadapt : Adapted ℱ Z)
    (hnonneg : ∀ j ω, 0 ≤ Z j ω) (hint : ∀ j, Integrable (Z j) μ)
    (hsuper : ∀ j < r, μ[Z (j + 1) | ℱ j] ≤ᵐ[μ] Z j) :
    (∀ lam : ℝ, 0 < lam →
      (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ (∫ ω, Z 0 ω ∂μ) / lam) ∧
    ((∀ᵐ ω ∂μ, Z 0 ω = 1) → ∀ lam : ℝ, 0 < lam →
      (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ 1 / lam) := by
  have h1 : ∀ lam : ℝ, 0 < lam →
      (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ (∫ ω, Z 0 ω ∂μ) / lam := by
    intro lam hlam
    rw [le_div_iff₀ hlam, mul_comm]
    exact Dev.Lemma6.final ℱ Z r hadapt hnonneg hint hsuper lam hlam
  refine ⟨h1, fun h lam hlam => ?_⟩
  have : ∫ ω, Z 0 ω ∂μ = 1 := by
    rw [integral_congr_ae h]; simp
  have := h1 lam hlam
  rwa [‹∫ ω, Z 0 ω ∂μ = 1›] at this

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_6 := @NonadaptiveSFT.chk_lemma_6
