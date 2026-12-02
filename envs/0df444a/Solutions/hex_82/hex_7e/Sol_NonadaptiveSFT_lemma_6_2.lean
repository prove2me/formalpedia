-- Prove2me | solution 2 for NonadaptiveSFT.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:23:08.630843+00:00
-- url     : https://prove2.me/submissions/b69384b8-7117-41cd-8f88-a6e9dbb98efc

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
namespace NonadaptiveSFT

/-- **Lemma 6** (Ville's maximal inequality), p.20 (PDF p.22).

M. Cheraghchi, J. Lyu, *A Nonadaptive Sparse Fourier Transform in Every Dimension*, STOC 2027
submission (manuscript sha256 b9a0e055…).

Let `(Z_j)_{j=0}^r` be nonnegative integrable random variables adapted to a filtration
`(F_j)_{j=0}^r` with `E[Z_{j+1} | F_j] ≤ Z_j` for `0 ≤ j < r`. Then for every `λ > 0`,
`Pr[max_{0≤j≤r} Z_j ≥ λ] ≤ E[Z_0]/λ`; in particular, if `Z_0 = 1`, the bound is `1/λ`.

**Formalization Note.** The process and the filtration are indexed by `ℕ`; only `j ≤ r` enters the
supermartingale hypothesis and the conclusion. A finite family `(Z_j, F_j)_{j ≤ r}` is the case
`Z_j = Z_r`, `F_j = F_r` for `j > r`, which satisfies every hypothesis. The event
`max_{j ≤ r} Z_j ≥ λ` is written `∃ j ≤ r, λ ≤ Z_j`. Conditional expectation is Mathlib's `μ[·|F_j]`,
and the inequality holds almost surely; `Z_0 = 1` is read almost surely. -/
theorem _root_.solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (r : ℕ) (hadapt : Adapted ℱ Z)
    (hnonneg : ∀ j ω, 0 ≤ Z j ω) (hint : ∀ j, Integrable (Z j) μ)
    (hsuper : ∀ j < r, μ[Z (j + 1) | ℱ j] ≤ᵐ[μ] Z j) :
    (∀ lam : ℝ, 0 < lam →
      (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ (∫ ω, Z 0 ω ∂μ) / lam) ∧
    ((∀ᵐ ω ∂μ, Z 0 ω = 1) → ∀ lam : ℝ, 0 < lam →
      (μ {ω | ∃ j ≤ r, lam ≤ Z j ω}).toReal ≤ 1 / lam)  := by
  classical
  have hSA : StronglyAdapted ℱ Z := hadapt.stronglyAdapted
  have hZm : ∀ j, Measurable (Z j) := fun j => ((hSA j).mono (ℱ.le j)).measurable
  set Z' : ℕ → Ω → ℝ := fun j ω => Z (min j r) ω with hZ'
  have hSA' : StronglyAdapted ℱ Z' := fun j => (hSA (min j r)).mono (ℱ.mono (min_le_left _ _))
  have hint' : ∀ j, Integrable (Z' j) μ := fun j => hint (min j r)
  have hsup' : Supermartingale Z' ℱ μ := by
    refine supermartingale_nat hSA' hint' (fun i => ?_)
    by_cases hi : i < r
    · have e1 : min (i + 1) r = i + 1 := by omega
      have e2 : min i r = i := by omega
      have : Z' (i + 1) = Z (i + 1) := by funext ω; simp only [hZ', e1]
      have : Z' i = Z i := by funext ω; simp only [hZ', e2]
      simpa [hZ', e1, e2] using hsuper i hi
    · have e1 : min (i + 1) r = r := by omega
      have e2 : min i r = r := by omega
      have hZr : StronglyMeasurable[ℱ i] (Z r) := (hSA r).mono (ℱ.mono (by omega))
      have : μ[Z' (i + 1) | ℱ i] = Z' i := by
        have : Z' (i + 1) = Z r := by funext ω; simp only [hZ', e1]
        rw [this]
        have h2 : Z' i = Z r := by funext ω; simp only [hZ', e2]
        rw [h2]
        exact condExp_of_stronglyMeasurable (ℱ.le i) hZr (hint r)
      exact Filter.Eventually.of_forall (fun ω => le_of_eq (congrFun this ω))
  have hA : ∀ lam : ℝ, 0 < lam → μ.real {ω | ∃ j ≤ r, lam ≤ Z j ω} ≤ (∫ ω, Z 0 ω ∂μ) / lam := by
    intro lam hlam
    set π : Ω → ℕ := fun ω => hittingBtwn Z' {y : ℝ | lam ≤ y} 0 r ω with hπ
    have hπst : IsStoppingTime ℱ (fun ω => (π ω : WithTop ℕ)) :=
      hSA'.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
    have hπle : ∀ ω, (π ω : WithTop ℕ) ≤ r := fun ω => by exact_mod_cast (hittingBtwn_le (u := Z') (s := {y : ℝ | lam ≤ y}) (n := 0) (m := r) ω)
    have hneg := hsup'.neg
    have hmono := hneg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hπst
      (fun ω => zero_le) hπle
    have hint_sv : Integrable (stoppedValue Z' (fun ω => (π ω : WithTop ℕ))) μ := by
      have := hneg.integrable_stoppedValue hπst hπle
      have h2 := this.neg
      refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [stoppedValue]
    have hE : ∫ ω, stoppedValue Z' (fun ω => (π ω : WithTop ℕ)) ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
      have hmono' : ∫ ω, -Z 0 ω ∂μ ≤ ∫ ω, -stoppedValue Z' (fun ω => (π ω : WithTop ℕ)) ω ∂μ := by
        simpa [stoppedValue, hZ'] using hmono
      rw [integral_neg, integral_neg] at hmono'
      linarith
    have hAm : MeasurableSet {ω | ∃ j ≤ r, lam ≤ Z j ω} := by
      have : {ω | ∃ j ≤ r, lam ≤ Z j ω} = ⋃ j ∈ Finset.range (r + 1), {ω | lam ≤ Z j ω} := by
        ext ω; simp [Nat.lt_succ_iff]
      rw [this]
      exact Finset.measurableSet_biUnion _ (fun j _ => measurableSet_le measurable_const (hZm j))
    have hpt : ∀ ω, {ω | ∃ j ≤ r, lam ≤ Z j ω}.indicator (fun _ => lam) ω ≤ stoppedValue Z' (fun ω => (π ω : WithTop ℕ)) ω := by
      intro ω
      by_cases hω : ∃ j ≤ r, lam ≤ Z j ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ j ≤ r, lam ≤ Z j ω} from hω)]
        have hmem : ∃ j ∈ Set.Icc 0 r, Z' j ω ∈ {y : ℝ | lam ≤ y} := by
          obtain ⟨j, hj, hj2⟩ := hω
          exact ⟨j, ⟨Nat.zero_le _, hj⟩, by simp only [hZ', Set.mem_setOf_eq, min_eq_left hj]; exact hj2⟩
        have := stoppedValue_hittingBtwn_mem hmem
        exact this
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ j ≤ r, lam ≤ Z j ω} from hω)]
        have : 0 ≤ stoppedValue Z' (fun ω => (π ω : WithTop ℕ)) ω := by
          simp only [stoppedValue, hZ']
          exact hnonneg _ _
        exact this
    have hI : ∫ ω, {ω | ∃ j ≤ r, lam ≤ Z j ω}.indicator (fun _ => lam) ω ∂μ ≤ ∫ ω, stoppedValue Z' (fun ω => (π ω : WithTop ℕ)) ω ∂μ :=
      integral_mono ((integrable_const lam).indicator hAm) hint_sv hpt
    rw [integral_indicator_const _ hAm] at hI
    rw [le_div_iff₀ hlam]
    simp only [smul_eq_mul] at hI
    nlinarith
  refine ⟨fun lam hlam => ?_, fun h1 lam hlam => ?_⟩
  · have := hA lam hlam
    simpa [measureReal_def] using this
  · have := hA lam hlam
    have h0 : ∫ ω, Z 0 ω ∂μ = 1 := by
      rw [integral_congr_ae h1]; simp
    rw [h0] at this
    simpa [measureReal_def] using this


end NonadaptiveSFT

