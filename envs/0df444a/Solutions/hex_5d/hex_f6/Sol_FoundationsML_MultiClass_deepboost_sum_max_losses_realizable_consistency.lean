-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_sum_max_losses_realizable_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:42.687817+00:00
-- url     : https://prove2.me/submissions/362a8591-36ae-4c9c-bf2a-3461babde3a1

import Mathlib

open MeasureTheory Filter Topology

namespace KHGAux

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- abstract realizable-consistency argument -/
lemma core (D : Measure Ω) [IsProbabilityMeasure D]
    (ψ : (Fin N → ℝ) → Ω → ℝ) (E : (Fin N → ℝ) → Set Ω) (c : ℝ) (hc : 0 < c)
    (hψm : ∀ α, Measurable (ψ α)) (hψnn : ∀ α p, 0 ≤ ψ α p) (hψb : ∀ α, ∃ C, ∀ p, ψ α p ≤ C)
    (hEm : ∀ α, MeasurableSet (E α)) (hptw : ∀ α p, p ∈ E α → c ≤ ψ α p) :
    (∀ α, 0 ≤ ∫ p, ψ α p ∂D) ∧
    (∀ α, (D (E α)).toReal ≤ (∫ p, ψ α p ∂D) / c) ∧
    (∀ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) → (D (E α₀)).toReal = 0 →
      (∀ B, (∀ (n : ℕ) p, p ∉ E α₀ → ψ (fun j => (n : ℝ) * α₀ j) p ≤ B) →
      (∀ p, p ∉ E α₀ → Tendsto (fun n : ℕ => ψ (fun j => (n : ℝ) * α₀ j) p) atTop (𝓝 0)) →
      (∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ∫ p, ψ α p ∂D < ε) ∧
      ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ∫ p, ψ (αs n) p ∂D) atTop (𝓝 0) →
        Tendsto (fun n => (D (E (αs n))).toReal) atTop (𝓝 0))) := by
  have hψi : ∀ α, Integrable (ψ α) D := by
    intro α
    obtain ⟨C, hC⟩ := hψb α
    refine (integrable_const C).mono' (hψm α).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hψnn α p)]; exact hC p
  have hRnn : ∀ α, 0 ≤ ∫ p, ψ α p ∂D := fun α => integral_nonneg (hψnn α)
  have herr : ∀ α, (D (E α)).toReal ≤ (∫ p, ψ α p ∂D) / c := by
    intro α
    have hpt : ∀ p, (E α).indicator (fun _ => c) p ≤ ψ α p := by
      intro p
      by_cases hp : p ∈ E α
      · rw [Set.indicator_of_mem hp]; exact hptw α p hp
      · rw [Set.indicator_of_notMem hp]; exact hψnn α p
    have hint := integral_mono ((integrable_const c).indicator (hEm α)) (hψi α) hpt
    rw [integral_indicator_const _ (hEm α), smul_eq_mul] at hint
    rw [le_div_iff₀ hc]
    simpa [Measure.real] using hint
  refine ⟨hRnn, herr, ?_⟩
  intro α₀ hα₀ herr0 B hB hlimp
  have hD0 : D (E α₀) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 herr0 with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂D, p ∉ E α₀ := by rw [ae_iff]; simpa using hD0
  have hlim : Tendsto (fun n : ℕ => ∫ p, ψ (fun j => (n : ℝ) * α₀ j) p ∂D) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := D)
      (F := fun (n : ℕ) p => ψ (fun j => (n : ℝ) * α₀ j) p) (f := fun _ => (0 : ℝ))
      (fun _ => B) (fun n => (hψm _).aestronglyMeasurable) (integrable_const _)
      (fun n => by
        filter_upwards [hae] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (hψnn _ p)]; exact hB n p hp)
      (by filter_upwards [hae] with p hp; exact hlimp p hp)
    simpa using this
  constructor
  · intro ε hε
    obtain ⟨n, hn⟩ := ((hlim.eventually (gt_mem_nhds hε))).exists
    exact ⟨fun j => (n : ℝ) * α₀ j, fun j => mul_nonneg (Nat.cast_nonneg n) (hα₀ j), hn⟩
  · intro αs hαs
    have hup : Tendsto (fun n => (∫ p, ψ (αs n) p ∂D) / c) atTop (𝓝 0) := by
      simpa using hαs.div_const c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => ENNReal.toReal_nonneg) (fun n => herr (αs n))

end KHGAux

open KHGAux in
open Finset in
theorem solution {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] {N : ℕ}
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : Fin N → X × L → ℝ) (hmeas : ∀ j, Measurable (h j)) (h01 : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1)
    (Φ : ℝ → ℝ) (hΦm : Monotone Φ) (hΦ0 : ∀ u, 0 ≤ Φ u) (hΦlim : Tendsto Φ atBot (𝓝 0))
    (hΦ1 : 0 < Φ 1) :
    let f : (Fin N → ℝ) → X × L → ℝ := fun α z => ∑ j, α j * h j z
    let T : (Fin N → ℝ) → X × L → L → ℝ := fun α p y =>
      if y = p.2 then 0 else Φ (1 - (f α p - f α (p.1, y)))
    let ℛsum : (Fin N → ℝ) → ℝ := fun α => ∫ p, ∑ y : L, T α p y ∂D
    let ℛmax : (Fin N → ℝ) → ℝ := fun α => ∫ p, univ.sup' univ_nonempty (T α p) ∂D
    let err : (Fin N → ℝ) → ℝ := fun α => (D {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)}).toReal
    (∀ α, err α ≤ ℛsum α / Φ 1 ∧ err α ≤ ℛmax α / Φ 1) ∧
    ((∃ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) ∧ err α₀ = 0) →
      ((∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛsum α < ε) ∧
        ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛsum (αs n)) atTop (𝓝 0) →
          Tendsto (fun n => err (αs n)) atTop (𝓝 0)) ∧
      ((∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛmax α < ε) ∧
        ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛmax (αs n)) atTop (𝓝 0) →
          Tendsto (fun n => err (αs n)) atTop (𝓝 0))) := by
  intro f T ℛsum ℛmax err
  have hΦmeas : Measurable Φ := hΦm.measurable
  have hfm : ∀ α (y : L), Measurable (fun p : X × L => f α (p.1, y)) := by
    intro α y
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((hmeas j).comp (measurable_fst.prodMk measurable_const))
  have hfm' : ∀ α, Measurable (f α) := by
    intro α
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hmeas j)
  have hTm : ∀ α y, Measurable (fun p => T α p y) := by
    intro α y
    refine Measurable.ite ?_ measurable_const
      (hΦmeas.comp (measurable_const.sub ((hfm' α).sub (hfm α y))))
    exact measurableSet_eq_fun measurable_const measurable_snd
  have hTnn : ∀ α p y, 0 ≤ T α p y := fun α p y => by
    simp only [T]; split_ifs
    · exact le_rfl
    · exact hΦ0 _
  have hfb : ∀ α z, |f α z| ≤ ∑ j, |α j| := by
    intro α z
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have := h01 j z
    calc |α j| * |h j z| ≤ |α j| * 1 :=
          mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
      _ = |α j| := mul_one _
  have hTb : ∀ α p y, T α p y ≤ Φ (1 + 2 * ∑ j, |α j|) := by
    intro α p y
    simp only [T]; split_ifs
    · exact hΦ0 _
    · apply hΦm
      have h1 := hfb α p; have h2 := hfb α (p.1, y)
      rw [abs_le] at h1 h2
      linarith [h1.1, h2.2]
  set E : (Fin N → ℝ) → Set (X × L) := fun α => {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)} with hE
  have hEm : ∀ α, MeasurableSet (E α) := by
    intro α
    have : E α = ⋃ y : L, ({p : X × L | y ≠ p.2} ∩ {p | f α p ≤ f α (p.1, y)}) := by
      ext p; simp [hE]
    rw [this]
    refine MeasurableSet.iUnion fun y => ?_
    refine MeasurableSet.inter ?_ (measurableSet_le (hfm' α) (hfm α y))
    exact (measurableSet_eq_fun measurable_const measurable_snd).compl
  have hbad : ∀ α p, p ∈ E α → ∃ y, Φ 1 ≤ T α p y := by
    rintro α p ⟨y, hy, hle⟩
    refine ⟨y, ?_⟩
    simp only [T, if_neg hy]
    exact hΦm (by linarith)
  -- realizable-case term facts
  have hscale : ∀ α₀ (n : ℕ) z, f (fun j => (n : ℝ) * α₀ j) z = n * f α₀ z := by
    intro α₀ n z; simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hTdom : ∀ α₀ (n : ℕ) p y, p ∉ E α₀ → T (fun j => (n : ℝ) * α₀ j) p y ≤ Φ 1 := by
    intro α₀ n p y hp
    simp only [T]; split_ifs with hy
    · exact hΦ0 _
    · apply hΦm
      have hgt : f α₀ (p.1, y) < f α₀ p := by
        by_contra hc; exact hp ⟨y, hy, not_lt.1 hc⟩
      rw [hscale, hscale]
      have : (0 : ℝ) ≤ n * (f α₀ p - f α₀ (p.1, y)) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      nlinarith
  have hTlim : ∀ α₀ p y, p ∉ E α₀ →
      Tendsto (fun n : ℕ => T (fun j => (n : ℝ) * α₀ j) p y) atTop (𝓝 0) := by
    intro α₀ p y hp
    by_cases hy : y = p.2
    · simp only [T, hy, if_true]; exact tendsto_const_nhds
    · simp only [T, hy, if_false]
      have hgt : 0 < f α₀ p - f α₀ (p.1, y) := by
        by_contra hc; exact hp ⟨y, hy, by linarith [not_lt.1 hc]⟩
      have : (fun n : ℕ => Φ (1 - (f (fun j => (n : ℝ) * α₀ j) p -
          f (fun j => (n : ℝ) * α₀ j) (p.1, y)))) =
          fun n : ℕ => Φ (1 - (n : ℝ) * (f α₀ p - f α₀ (p.1, y))) := by
        funext n; rw [hscale, hscale]; ring_nf
      rw [this]
      apply hΦlim.comp
      apply tendsto_atBot_add_const_left
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_natCast_atTop_atTop).atTop_mul_const hgt
  -- sum aggregation
  have Csum := core D (fun α p => ∑ y : L, T α p y) E (Φ 1) hΦ1
    (fun α => Finset.measurable_sum _ fun y _ => hTm α y)
    (fun α p => Finset.sum_nonneg fun y _ => hTnn α p y)
    (fun α => ⟨Fintype.card L * Φ (1 + 2 * ∑ j, |α j|), fun p => by
      calc ∑ y : L, T α p y ≤ ∑ _y : L, Φ (1 + 2 * ∑ j, |α j|) :=
            Finset.sum_le_sum fun y _ => hTb α p y
        _ = _ := by simp⟩)
    hEm (fun α p hp => by
      obtain ⟨y, hy⟩ := hbad α p hp
      exact hy.trans (Finset.single_le_sum (f := fun y => T α p y) (fun y _ => hTnn α p y)
        (Finset.mem_univ y)))
  -- max aggregation
  have hsupm : ∀ α, Measurable (fun p => univ.sup' univ_nonempty (T α p)) := by
    intro α
    have := Finset.measurable_sup' (univ_nonempty (α := L)) (f := fun y p => T α p y)
      (fun y _ => hTm α y)
    convert this using 1
    funext p; rw [Finset.sup'_apply]
  have Cmax := core D (fun α p => univ.sup' univ_nonempty (T α p)) E (Φ 1) hΦ1 hsupm
    (fun α p => by
      obtain ⟨y⟩ := (inferInstance : Nonempty L)
      exact (hTnn α p y).trans (le_sup' (T α p) (mem_univ y)))
    (fun α => ⟨Φ (1 + 2 * ∑ j, |α j|), fun p => sup'_le _ _ fun y _ => hTb α p y⟩)
    hEm (fun α p hp => by
      obtain ⟨y, hy⟩ := hbad α p hp
      exact hy.trans (le_sup' (T α p) (mem_univ y)))
  refine ⟨fun α => ⟨Csum.2.1 α, Cmax.2.1 α⟩, ?_⟩
  rintro ⟨α₀, hα₀, herr0⟩
  refine ⟨Csum.2.2 α₀ hα₀ herr0 (Fintype.card L * Φ 1) (fun n p hp => ?_) (fun p hp => ?_),
    Cmax.2.2 α₀ hα₀ herr0 (Φ 1) (fun n p hp => ?_) (fun p hp => ?_)⟩
  · calc ∑ y : L, T (fun j => (n : ℝ) * α₀ j) p y ≤ ∑ _y : L, Φ 1 :=
          Finset.sum_le_sum fun y _ => hTdom α₀ n p y hp
      _ = _ := by simp
  · have : (0 : ℝ) = ∑ _y : L, (0 : ℝ) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun y _ => hTlim α₀ p y hp
  · exact sup'_le _ _ fun y _ => hTdom α₀ n p y hp
  · have hsum : Tendsto (fun n : ℕ => ∑ y : L, T (fun j => (n : ℝ) * α₀ j) p y) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ _y : L, (0 : ℝ) := by simp
      rw [this]
      exact tendsto_finsetSum _ fun y _ => hTlim α₀ p y hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => ?_)
      (fun n => ?_)
    · obtain ⟨y⟩ := (inferInstance : Nonempty L)
      exact (hTnn _ p y).trans (le_sup' _ (mem_univ y))
    · exact sup'_le _ _ fun y _ => Finset.single_le_sum
        (f := fun y => T (fun j => (n : ℝ) * α₀ j) p y) (fun y _ => hTnn _ p y) (mem_univ y)
