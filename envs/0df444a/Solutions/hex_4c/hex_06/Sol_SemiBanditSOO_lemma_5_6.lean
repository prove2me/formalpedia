-- Prove2me | solution 1 for SemiBanditSOO.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:13:57.972907+00:00
-- url     : https://prove2.me/submissions/c67fdfea-673b-40a7-b22c-87c758b2e8a5

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace SemiBanditSOO

/-- **Lemma 5.6 (variance budget of a `[0, 1]`-valued process).** Harada, Kawase, Sumita, *Beyond
Monotonicity: Stochastic Online Optimization under Semi-Bandit Feedback*, arXiv:2611.02739v1,
Lemma 5.6, p.23.

Let `(Y_h)_{h=0}^H` be a process adapted to a filtration `(ℱ_h)_{h=0}^H` and taking values in
`[0, 1]`, and let `d_h = Y_h − 𝔼[Y_{h+1} | ℱ_h]` for `0 ≤ h < H`. Then
`𝔼[Σ_{h=0}^{H−1} Var(Y_{h+1} | ℱ_h)] ≤ 𝔼[Y_H²] − 𝔼[Y_0²] + 2 𝔼[Σ_{h=0}^{H−1} (d_h)₊]`.
If, in addition, `(Y_h)` is a supermartingale, that is, `d_h ≥ 0` for every `h`, then the
right-hand side is at most `1`.

**Formalization Note.** The filtration is indexed by `ℕ` (only `ℱ_0, …, ℱ_H` enter); the process is
constrained only for `h ≤ H`. `Var(· | ℱ_h)` is Mathlib's `condVar`. Conditional expectations are
defined almost everywhere, so "`d_h ≥ 0`" is `0 ≤ d_h` almost everywhere. -/
theorem _root_.solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (H : ℕ)
    (hadapt : ∀ h ≤ H, StronglyMeasurable[ℱ h] (Y h))
    (hY01 : ∀ h ≤ H, ∀ ω, Y h ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, ∑ h ∈ Finset.range H, ProbabilityTheory.condVar (ℱ h) (Y (h + 1)) μ ω ∂μ ≤
      ∫ ω, Y H ω ^ 2 ∂μ - ∫ ω, Y 0 ω ^ 2 ∂μ +
        2 * ∫ ω, ∑ h ∈ Finset.range H, max (Y h ω - (μ[Y (h + 1) | ℱ h]) ω) 0 ∂μ) ∧
    ((∀ h < H, 0 ≤ᵐ[μ] fun ω => Y h ω - (μ[Y (h + 1) | ℱ h]) ω) →
      ∫ ω, Y H ω ^ 2 ∂μ - ∫ ω, Y 0 ω ^ 2 ∂μ +
        2 * ∫ ω, ∑ h ∈ Finset.range H, max (Y h ω - (μ[Y (h + 1) | ℱ h]) ω) 0 ∂μ ≤ 1)  := by
  classical
  have hmeas : ∀ h ≤ H, Measurable (Y h) := fun h hh => ((hadapt h hh).mono (ℱ.le h)).measurable
  have hYi : ∀ h ≤ H, Integrable (Y h) μ := fun h hh =>
    Integrable.of_bound (hmeas h hh).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hY01 h hh ω).1, (hY01 h hh ω).2])
  have hYsq : ∀ h ≤ H, Integrable (fun ω => Y h ω ^ 2) μ := fun h hh =>
    Integrable.of_bound ((hmeas h hh).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hY01 h hh ω).1, (hY01 h hh ω).2])
  set m : ℕ → Ω → ℝ := fun h => μ[Y (h + 1) | ℱ h] with hm
  have hm01 : ∀ h < H, ∀ᵐ ω ∂μ, 0 ≤ m h ω ∧ m h ω ≤ 1 := by
    intro h hh
    have h0 := condExp_mono (m := ℱ h) (integrable_const (0 : ℝ)) (hYi (h + 1) hh)
      (Filter.Eventually.of_forall fun ω => (hY01 (h + 1) hh ω).1)
    have h1 := condExp_mono (m := ℱ h) (hYi (h + 1) hh) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω => (hY01 (h + 1) hh ω).2)
    rw [condExp_const (ℱ.le h)] at h0 h1
    filter_upwards [h0, h1] with ω a b
    exact ⟨a, b⟩
  have hmi : ∀ h < H, Integrable (m h) μ := fun h hh => integrable_condExp
  have hmsq : ∀ h < H, Integrable (fun ω => m h ω ^ 2) μ := by
    intro h hh
    refine Integrable.of_bound ((stronglyMeasurable_condExp.mono (ℱ.le h)).measurable.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hm01 h hh] with ω ⟨a, b⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hvar : ∀ h < H, ∫ ω, ProbabilityTheory.condVar (ℱ h) (Y (h + 1)) μ ω ∂μ
      = ∫ ω, Y (h + 1) ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ := by
    intro h hh
    have hmem : MemLp (Y (h + 1)) 2 μ := by
      refine MemLp.of_bound (hmeas (h + 1) hh).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hY01 (h + 1) hh ω).1, (hY01 (h + 1) hh ω).2]
    have e := ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le h) hmem
    have e2 : ∫ ω, ProbabilityTheory.condVar (ℱ h) (Y (h + 1)) μ ω ∂μ
        = ∫ ω, ((μ[(Y (h + 1)) ^ 2 | ℱ h]) ω - (m h ω) ^ 2) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [e] with ω hω
      simpa [hm] using hω
    rw [e2, integral_sub integrable_condExp (hmsq h hh), integral_condExp (ℱ.le h)]
    rfl
  have hsumVar : ∫ ω, ∑ h ∈ Finset.range H, ProbabilityTheory.condVar (ℱ h) (Y (h + 1)) μ ω ∂μ
      = ∑ h ∈ Finset.range H, (∫ ω, Y (h + 1) ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ) := by
    rw [integral_finset_sum _ (fun h _ => ProbabilityTheory.integrable_condVar)]
    exact Finset.sum_congr rfl (fun h hh => hvar h (Finset.mem_range.1 hh))
  have htel : ∑ h ∈ Finset.range H, (∫ ω, Y (h + 1) ω ^ 2 ∂μ - ∫ ω, Y h ω ^ 2 ∂μ)
      = ∫ ω, Y H ω ^ 2 ∂μ - ∫ ω, Y 0 ω ^ 2 ∂μ :=
    Finset.sum_range_sub (fun h => ∫ ω, Y h ω ^ 2 ∂μ) H
  have hmaxi : ∀ h < H, Integrable (fun ω => max (Y h ω - m h ω) 0) μ := fun h hh =>
    ((hYi h hh.le).sub (hmi h hh)).pos_part
  have hpt : ∀ h < H, ∫ ω, Y h ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ ≤ 2 * ∫ ω, max (Y h ω - m h ω) 0 ∂μ := by
    intro h hh
    have hae : ∀ᵐ ω ∂μ, Y h ω ^ 2 - m h ω ^ 2 ≤ 2 * max (Y h ω - m h ω) 0 := by
      filter_upwards [hm01 h hh] with ω ⟨a, b⟩
      have h1 := (hY01 h hh.le ω).1
      have h2 := (hY01 h hh.le ω).2
      rcases le_or_gt (m h ω) (Y h ω) with hle | hlt
      · rw [max_eq_left (by linarith)]; nlinarith
      · rw [max_eq_right (by linarith)]; nlinarith
    have hI : Integrable (fun ω => Y h ω ^ 2 - m h ω ^ 2) μ := (hYsq h hh.le).sub (hmsq h hh)
    have hJ : Integrable (fun ω => 2 * max (Y h ω - m h ω) 0) μ := (hmaxi h hh).const_mul 2
    have := integral_mono_ae hI hJ hae
    rw [integral_sub (hYsq h hh.le) (hmsq h hh), integral_const_mul] at this
    exact this
  have hmaxsum : ∫ ω, ∑ h ∈ Finset.range H, max (Y h ω - m h ω) 0 ∂μ
      = ∑ h ∈ Finset.range H, ∫ ω, max (Y h ω - m h ω) 0 ∂μ :=
    integral_finset_sum _ (fun h hh => hmaxi h (Finset.mem_range.1 hh))
  constructor
  · rw [hsumVar, hmaxsum, Finset.mul_sum]
    have e : ∀ h ∈ Finset.range H, (∫ ω, Y (h + 1) ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ)
        = (∫ ω, Y (h + 1) ω ^ 2 ∂μ - ∫ ω, Y h ω ^ 2 ∂μ) + (∫ ω, Y h ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ) := by
      intro h _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, htel]
    have : ∑ h ∈ Finset.range H, (∫ ω, Y h ω ^ 2 ∂μ - ∫ ω, m h ω ^ 2 ∂μ)
        ≤ ∑ h ∈ Finset.range H, 2 * ∫ ω, max (Y h ω - m h ω) 0 ∂μ :=
      Finset.sum_le_sum (fun h hh => hpt h (Finset.mem_range.1 hh))
    linarith
  · intro hd
    have hmaxeq : ∀ h < H, ∫ ω, max (Y h ω - m h ω) 0 ∂μ = ∫ ω, Y h ω ∂μ - ∫ ω, Y (h + 1) ω ∂μ := by
      intro h hh
      have : ∫ ω, max (Y h ω - m h ω) 0 ∂μ = ∫ ω, (Y h ω - m h ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hd h hh] with ω hω
        exact max_eq_left hω
      rw [this, integral_sub (hYi h hh.le) (hmi h hh)]
      congr 1
      exact integral_condExp (ℱ.le h)
    rw [hmaxsum, Finset.sum_congr rfl (fun h hh => hmaxeq h (Finset.mem_range.1 hh))]
    have htel2 : ∑ h ∈ Finset.range H, (∫ ω, Y h ω ∂μ - ∫ ω, Y (h + 1) ω ∂μ) = ∫ ω, Y 0 ω ∂μ - ∫ ω, Y H ω ∂μ := by
      have := Finset.sum_range_sub (fun h => ∫ ω, Y h ω ∂μ) H
      rw [← neg_sub (∫ ω, Y H ω ∂μ), ← this, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun h _ => by ring)
    rw [htel2]
    have hH := hYi H le_rfl
    have h0 := hYi 0 (Nat.zero_le H)
    have hHs := hYsq H le_rfl
    have h0s := hYsq 0 (Nat.zero_le H)
    have e : ∫ ω, Y H ω ^ 2 ∂μ - ∫ ω, Y 0 ω ^ 2 ∂μ + 2 * (∫ ω, Y 0 ω ∂μ - ∫ ω, Y H ω ∂μ)
        = ∫ ω, (Y H ω ^ 2 - Y 0 ω ^ 2 + 2 * (Y 0 ω - Y H ω)) ∂μ := by
      have hA : Integrable (fun ω => Y H ω ^ 2 - Y 0 ω ^ 2) μ := hHs.sub h0s
      have hB : Integrable (fun ω => 2 * (Y 0 ω - Y H ω)) μ := (h0.sub hH).const_mul 2
      rw [integral_add hA hB, integral_sub hHs h0s, integral_const_mul, integral_sub h0 hH]
    rw [e]
    have : ∫ ω, (Y H ω ^ 2 - Y 0 ω ^ 2 + 2 * (Y 0 ω - Y H ω)) ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ := by
      have hA : Integrable (fun ω => Y H ω ^ 2 - Y 0 ω ^ 2) μ := hHs.sub h0s
      have hB : Integrable (fun ω => 2 * (Y 0 ω - Y H ω)) μ := (h0.sub hH).const_mul 2
      refine integral_mono (hA.add hB) (integrable_const _) (fun ω => ?_)
      have a1 := (hY01 H le_rfl ω).1
      have a2 := (hY01 H le_rfl ω).2
      have b1 := (hY01 0 (Nat.zero_le H) ω).1
      have b2 := (hY01 0 (Nat.zero_le H) ω).2
      nlinarith
    simpa using this


end SemiBanditSOO

