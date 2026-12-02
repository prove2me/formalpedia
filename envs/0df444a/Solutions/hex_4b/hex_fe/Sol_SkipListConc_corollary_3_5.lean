-- Prove2me | solution 1 for SkipListConc.corollary_3_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:44:12.459075+00:00
-- url     : https://prove2.me/submissions/bcd52613-3267-4ff7-89bf-5eae97798c1c

import Mathlib
import Definitions.hex_b7.hex_fa.Def_SkipListConc_IsThick
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_5b.hex_93.Def_SkipListConc_heightPMF
import Theorems.hex_53.hex_ad.Thm_SkipListConc_lemma_3_2
import Theorems.hex_39.hex_ef.Thm_SkipListConc_lemma_3_4

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.C35

open SkipListConc

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma measF_slice (p : ℝ) (K : ℕ) (c : ℕ) : Measurable (F p (K := K) c) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  have h1 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => ((w.2.1 c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
  exact (measurable_const.add h1).add (measurable_snd.comp measurable_snd)

lemma measF {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (K : ℕ) (A : Ω → ℕ)
    (W : Ω → ℝ × (ℕ → Fin K) × ℕ) (hA : Measurable A) (hW : Measurable W) :
    Measurable (fun ω => F p (A ω) (W ω)) := by
  have : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  exact this.comp (hA.prodMk hW)

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma height_meas {Ω : Type*} [m : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (i : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ i → Measurable (ξ (x, k))) : Measurable (height p ξ x i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · have h1 := h 1 le_rfl le_rfl
      have h2 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => (((w.2.1 0 : ℕ) + 1) + w.2.2)) :=
        ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
          (measurable_snd.comp measurable_snd)
      exact h2.comp h1
    · have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (n + 2) (by omega) le_rfl
      have := measF p K _ _ h1 h2
      have e : height p ξ x (n + 1 + 1) = fun ω => F p (height p ξ x (n + 1) ω) (ξ (x, n + 2) ω) := by
        funext ω; exact height_succ p ξ x n ω
      rw [e]; exact this


lemma hazard (p : ℝ) (hp0 : 0 < p) {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α)
    (j : ℕ) (hmeasξ : ∀ i, Measurable (ξ i)) (hth : IsThick p (heightPMF P p ξ x j))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h0 : P {ω | ℓ ≤ height p ξ x j ω} ≠ 0) :
    ENNReal.ofReal p ≤ ProbabilityTheory.cond P {ω | ℓ ≤ height p ξ x j ω}
            {ω | ℓ + 1 ≤ height p ξ x j ω} := by
  have hH : Measurable (height p ξ x j) := height_meas p ξ x j (fun k _ _ => hmeasξ _)
  have hmeas : ∀ r : ℕ, MeasurableSet {ω | height p ξ x j ω = r} :=
    fun r => hH (measurableSet_singleton r)
  have hdisj : ∀ s : ℕ, Pairwise (Function.onFun Disjoint
      fun r : ℕ => {ω | height p ξ x j ω = s + r}) := by
    intro s a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    exact hab (by omega)
  have hunion : ∀ s : ℕ, P {ω | s ≤ height p ξ x j ω} =
      ∑' r : ℕ, P {ω | height p ξ x j ω = s + r} := by
    intro s
    have : {ω | s ≤ height p ξ x j ω} = ⋃ r : ℕ, {ω | height p ξ x j ω = s + r} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h; exact ⟨height p ξ x j ω - s, by omega⟩
      · rintro ⟨r, hr⟩; omega
    rw [this, measure_iUnion (hdisj s) (fun r => hmeas _)]
  have hstep : ∀ r : ℕ, ENNReal.ofReal p * P {ω | height p ξ x j ω = ℓ + r} ≤
      P {ω | height p ξ x j ω = ℓ + 1 + r} := by
    intro r
    have h1 := hth.2.2.2.2.2 (ℓ + r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have e1 : P {ω | height p ξ x j ω = ℓ + r} =
        ENNReal.ofReal (heightPMF P p ξ x j (ℓ + r)) := by
      unfold heightPMF; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e2 : P {ω | height p ξ x j ω = ℓ + 1 + r} =
        ENNReal.ofReal (heightPMF P p ξ x j (ℓ + r + 1)) := by
      have : ℓ + 1 + r = ℓ + r + 1 := by omega
      unfold heightPMF; rw [this, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e1, e2, ← ENNReal.ofReal_mul hp0.le]
    exact ENNReal.ofReal_le_ofReal h1
  have hs : MeasurableSet {ω | ℓ ≤ height p ξ x j ω} := hH measurableSet_Ici
  have hsub : {ω | ℓ + 1 ≤ height p ξ x j ω} ⊆ {ω | ℓ ≤ height p ξ x j ω} := by
    intro ω h; simp only [Set.mem_setOf_eq] at *; omega
  rw [ProbabilityTheory.cond_apply hs, Set.inter_eq_right.2 hsub]
  have hkey : ENNReal.ofReal p * P {ω | ℓ ≤ height p ξ x j ω} ≤
      P {ω | ℓ + 1 ≤ height p ξ x j ω} := by
    rw [hunion ℓ, hunion (ℓ + 1), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hstep
  have hfin : P {ω | ℓ ≤ height p ξ x j ω} ≠ ⊤ := measure_ne_top _ _
  calc ENNReal.ofReal p = (P {ω | ℓ ≤ height p ξ x j ω})⁻¹ *
        (P {ω | ℓ ≤ height p ξ x j ω} * ENNReal.ofReal p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hfin, one_mul]
    _ ≤ _ := (by gcongr; rwa [mul_comm])

end SkipListConc.Dev.C35

namespace SkipListConc

theorem chk_corollary_3_5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α)
    (j : ℕ) (hj : 1 ≤ j) :
    IsThick p (heightPMF P p ξ x j) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → P {ω | ℓ ≤ height p ξ x j ω} ≠ 0 →
        ENNReal.ofReal p ≤
          ProbabilityTheory.cond P {ω | ℓ ≤ height p ξ x j ω}
            {ω | ℓ + 1 ≤ height p ξ x j ω} := by
  have hP := hξ.isProbabilityMeasure
  have hth : IsThick p (heightPMF P p ξ x j) := by
    induction j, hj using Nat.le_induction with
    | base => exact (lemma_3_2.{0, _, _} p hp0 hp1).2.2 K hK P μJ ξ hξ x
    | succ n hn ih =>
      exact lemma_3_4 p hp0 hp1 K hK P μJ ξ hξ x n hn p hp0 hp1.le ih
        (fun c hc => (lemma_3_2.{0, 0, 0} p hp0 hp1).2.1 K hK μJ hξ.isProbabilityMeasure_jump c hc)
  exact ⟨hth, fun ℓ hℓ h0 => Dev.C35.hazard p hp0 P ξ x j hξ.measurable hth ℓ hℓ h0⟩

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_corollary_3_5 := @SkipListConc.chk_corollary_3_5
