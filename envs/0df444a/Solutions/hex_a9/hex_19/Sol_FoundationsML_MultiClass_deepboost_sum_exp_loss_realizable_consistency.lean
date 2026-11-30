-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_sum_exp_loss_realizable_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:07:58.546056+00:00
-- url     : https://prove2.me/submissions/23d9aa89-0504-4aac-9d38-cf17e7d95f45

import Mathlib

open MeasureTheory Filter Topology

open Finset in
theorem solution {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] {N : ℕ}
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : Fin N → X × L → ℝ) (hmeas : ∀ j, Measurable (h j)) (h01 : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1) :
    let f : (Fin N → ℝ) → X × L → ℝ := fun α z => ∑ j, α j * h j z
    let ℛ : (Fin N → ℝ) → ℝ := fun α => ∫ p, ∑ y : L,
      (if y = p.2 then 0 else Real.exp (1 - (f α p - f α (p.1, y)))) ∂D
    let err : (Fin N → ℝ) → ℝ := fun α => (D {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)}).toReal
    (∀ α, 0 ≤ ℛ α) ∧
    (∀ α, err α ≤ ℛ α / Real.exp 1) ∧
    ((∃ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) ∧ err α₀ = 0) →
      (∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛ α < ε) ∧
      ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛ (αs n)) atTop (𝓝 0) →
        Tendsto (fun n => err (αs n)) atTop (𝓝 0)) := by
  intro f ℛ err
  -- measurability
  have hfm : ∀ α (y : L), Measurable (fun p : X × L => f α (p.1, y)) := by
    intro α y
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((hmeas j).comp (measurable_fst.prodMk measurable_const))
  have hfm' : ∀ α, Measurable (f α) := by
    intro α
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hmeas j)
  set ψ : (Fin N → ℝ) → X × L → ℝ := fun α p => ∑ y : L,
    (if y = p.2 then 0 else Real.exp (1 - (f α p - f α (p.1, y)))) with hψ
  have hψm : ∀ α, Measurable (ψ α) := by
    intro α
    refine Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.ite ?_ measurable_const
      (Real.measurable_exp.comp (measurable_const.sub ((hfm' α).sub (hfm α y))))
    exact measurableSet_eq_fun measurable_const measurable_snd
  have hψnn : ∀ α p, 0 ≤ ψ α p := fun α p =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  -- boundedness of the scores
  have hfb : ∀ α z, |f α z| ≤ ∑ j, |α j| := by
    intro α z
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have := h01 j z
    calc |α j| * |h j z| ≤ |α j| * 1 :=
          mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
      _ = |α j| := mul_one _
  have hψb : ∀ α p, ψ α p ≤ Fintype.card L * Real.exp (1 + 2 * ∑ j, |α j|) := by
    intro α p
    calc ψ α p ≤ ∑ _y : L, Real.exp (1 + 2 * ∑ j, |α j|) := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · positivity
          · apply Real.exp_le_exp.2
            have h1 := hfb α p; have h2 := hfb α (p.1, y)
            rw [abs_le] at h1 h2
            linarith [h1.1, h2.2]
      _ = _ := by simp
  have hψi : ∀ α, Integrable (ψ α) D := by
    intro α
    refine (integrable_const (Fintype.card L * Real.exp (1 + 2 * ∑ j, |α j|))).mono'
      (hψm α).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hψnn α p)]
    exact hψb α p
  have hR : ∀ α, ℛ α = ∫ p, ψ α p ∂D := fun α => rfl
  have hRnn : ∀ α, 0 ≤ ℛ α := fun α => integral_nonneg (hψnn α)
  -- the error set
  set E : (Fin N → ℝ) → Set (X × L) := fun α => {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)} with hE
  have hEm : ∀ α, MeasurableSet (E α) := by
    intro α
    have : E α = ⋃ y : L, ({p : X × L | y ≠ p.2} ∩ {p | f α p ≤ f α (p.1, y)}) := by
      ext p; simp [hE]
    rw [this]
    refine MeasurableSet.iUnion fun y => ?_
    refine MeasurableSet.inter ?_ (measurableSet_le (hfm' α) (hfm α y))
    exact (measurableSet_eq_fun measurable_const measurable_snd).compl
  have hptw : ∀ α p, (E α).indicator (fun _ => Real.exp 1) p ≤ ψ α p := by
    intro α p
    by_cases hp : p ∈ E α
    · rw [Set.indicator_of_mem hp]
      obtain ⟨y, hy, hle⟩ := hp
      have hterm : Real.exp 1 ≤
          (if y = p.2 then 0 else Real.exp (1 - (f α p - f α (p.1, y)))) := by
        rw [if_neg hy]; exact Real.exp_le_exp.2 (by linarith)
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun y => (if y = p.2 then 0 else
        Real.exp (1 - (f α p - f α (p.1, y))))) (fun y _ => by split_ifs <;> positivity)
        (Finset.mem_univ y)
    · rw [Set.indicator_of_notMem hp]; exact hψnn α p
  have herr : ∀ α, err α ≤ ℛ α / Real.exp 1 := by
    intro α
    have hint := integral_mono ((integrable_const (Real.exp 1)).indicator (hEm α)) (hψi α)
      (hptw α)
    rw [integral_indicator_const _ (hEm α), smul_eq_mul] at hint
    rw [le_div_iff₀ (Real.exp_pos 1), hR]
    simpa [err, Measure.real, hE] using hint
  refine ⟨hRnn, herr, ?_⟩
  rintro ⟨α₀, hα₀, herr0⟩
  -- realizable: scaling drives the surrogate risk to zero
  have hD0 : D (E α₀) = 0 := by
    have := (ENNReal.toReal_eq_zero_iff _).1 herr0
    rcases this with h0 | htop
    · simpa [hE] using h0
    · exact absurd htop (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂D, p ∉ E α₀ := by
    rw [ae_iff]; simpa using hD0
  have hscale : ∀ (n : ℕ) z, f (fun j => (n : ℝ) * α₀ j) z = n * f α₀ z := by
    intro n z; simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hlim : Tendsto (fun n : ℕ => ℛ (fun j => (n : ℝ) * α₀ j)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := D)
      (F := fun (n : ℕ) p => ψ (fun j => (n : ℝ) * α₀ j) p) (f := fun _ => (0 : ℝ))
      (fun _ => Fintype.card L * Real.exp 1)
      (fun n => (hψm _).aestronglyMeasurable) (integrable_const _)
      (fun n => by
        filter_upwards [hae] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (hψnn _ p)]
        calc ψ (fun j => (n : ℝ) * α₀ j) p ≤ ∑ _y : L, Real.exp 1 := by
              refine Finset.sum_le_sum fun y _ => ?_
              split_ifs with hy
              · positivity
              · apply Real.exp_le_exp.2
                have hgt : f α₀ (p.1, y) < f α₀ p := by
                  by_contra hc; exact hp ⟨y, hy, not_lt.1 hc⟩
                rw [hscale, hscale]
                have : (0 : ℝ) ≤ n * (f α₀ p - f α₀ (p.1, y)) :=
                  mul_nonneg (Nat.cast_nonneg n) (by linarith)
                nlinarith
          _ = _ := by simp)
      (by
        filter_upwards [hae] with p hp
        have : (0 : ℝ) = ∑ y : L, (0 : ℝ) := by simp
        rw [this]
        refine tendsto_finsetSum _ fun y _ => ?_
        by_cases hy : y = p.2
        · simp only [hy, if_true]; exact tendsto_const_nhds
        · simp only [hy, if_false]
          have hgt : 0 < f α₀ p - f α₀ (p.1, y) := by
            by_contra hc; exact hp ⟨y, hy, by linarith [not_lt.1 hc]⟩
          have : (fun n : ℕ => Real.exp (1 - (f (fun j => (n : ℝ) * α₀ j) p -
              f (fun j => (n : ℝ) * α₀ j) (p.1, y)))) =
              fun n : ℕ => Real.exp (1 - (n : ℝ) * (f α₀ p - f α₀ (p.1, y))) := by
            funext n; rw [hscale, hscale]; ring_nf
          rw [this]
          apply Real.tendsto_exp_atBot.comp
          apply tendsto_atBot_add_const_left
          apply tendsto_neg_atTop_atBot.comp
          exact (tendsto_natCast_atTop_atTop).atTop_mul_const hgt)
    simpa [hR] using this
  constructor
  · intro ε hε
    obtain ⟨n, hn⟩ := ((hlim.eventually (gt_mem_nhds hε))).exists
    exact ⟨fun j => (n : ℝ) * α₀ j, fun j => mul_nonneg (Nat.cast_nonneg n) (hα₀ j), hn⟩
  · intro αs hαs
    have hup : Tendsto (fun n => ℛ (αs n) / Real.exp 1) atTop (𝓝 0) := by
      simpa using hαs.div_const (Real.exp 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => ENNReal.toReal_nonneg) (fun n => herr (αs n))
