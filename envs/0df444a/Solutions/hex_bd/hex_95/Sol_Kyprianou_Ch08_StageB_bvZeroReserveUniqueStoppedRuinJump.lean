-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvZeroReserveUniqueStoppedRuinJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:57:14.137866+00:00
-- url     : https://prove2.me/submissions/fbfb0ac2-40e5-426c-b229-2da0b9240978

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem strict_ruin_mark
    (f L : ℝ≥0 → ℝ) (hf0 : f 0 = 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (L t)))
    (hDeparture : ∀ s, f s = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (s + u))
    (r : ℝ≥0)
    (hr : sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u < 0} = (r : WithTop ℝ≥0)) :
    0 < r ∧ f r < 0 ∧ 0 ≤ L r := by
  let S : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u < 0}
  change sInf S = _ at hr
  have hmin (t : ℝ≥0) (ht : 0 < t) (ht' : f t < 0) : r ≤ t := by
    have hh := sInf_le (s := S) (show (t : WithTop ℝ≥0) ∈ S from ⟨t, ht, rfl, ht'⟩)
    rwa [hr, WithTop.coe_le_coe] at hh
  have hNear (e : ℝ≥0) (he : 0 < e) :
      ∃ s : ℝ≥0, 0 < s ∧ r ≤ s ∧ s < r + e ∧ f s < 0 := by
    have hlt : sInf S < ((r + e : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hr, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right r he
    obtain ⟨t, ht, htlt⟩ := sInf_lt_iff.mp hlt
    obtain ⟨s, hs, rfl, hsneg⟩ := ht
    exact ⟨s, hs, hmin s hs hsneg, WithTop.coe_lt_coe.mp htlt, hsneg⟩
  have hneg : f r < 0 := by
    by_contra! hnn
    rcases hnn.eq_or_lt with hzero | hpos
    · obtain ⟨e, he, hd⟩ := hDeparture r hzero.symm
      obtain ⟨s, hs, hrs, hse, hsn⟩ := hNear e he
      have hrs' : r < s := by
        refine lt_of_le_of_ne hrs ?_
        intro h
        exact (ne_of_lt hsn) (h ▸ hzero.symm)
      have hsmall : s - r < e := (tsub_lt_iff_left hrs).2 hse
      have hdone := hd (s - r) (tsub_pos_iff_lt.mpr hrs') hsmall
      rw [add_tsub_cancel_of_le hrs] at hdone
      exact (not_lt_of_ge hdone.le) hsn
    · obtain ⟨δ, hδ, hb⟩ := (Metric.continuousWithinAt_iff.mp (hRight r)) (f r) hpos
      let e : ℝ≥0 := ⟨δ, hδ.le⟩
      obtain ⟨s, _, hrs, hse, hsn⟩ := hNear e hδ
      have hdist : dist s r < δ := by
        change dist (s : ℝ) (r : ℝ) < δ
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs))]
        have hm : (s : ℝ) < (r : ℝ) + δ := by exact_mod_cast hse
        linarith
      have hb' := hb (show s ∈ Ici r from hrs) hdist
      rw [Real.dist_eq] at hb'
      linarith [(abs_lt.mp hb').1]
  have hrpos : 0 < r := pos_iff_ne_zero.mpr (fun h => (ne_of_lt hneg) (h ▸ hf0))
  have : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
  have hL0 : 0 ≤ L r := by
    apply ge_of_tendsto (hLeft r hrpos)
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra! hn
    have ht0 : 0 < t := pos_iff_ne_zero.mpr (fun he => (ne_of_lt hn) (he ▸ hf0))
    exact (not_le.mpr (show t < r from ht)) (hmin t ht0 hn)
  exact ⟨hrpos, hneg, hL0⟩

/-- The stopped physical marked measure contributes exactly the mark at the
    first strict ruin, if that crossing occurs by the deterministic horizon. -/
theorem solution
    (f L : ℝ≥0 → ℝ) (hf : Measurable f) (hL : Measurable L) (hf0 : f 0 = 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (L t)))
    (hDeparture : ∀ s, f s = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (s + u))
    (q c : ℝ) (H : ℝ≥0) :
    let τ : WithTop ℝ≥0 := sInf {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u < 0}
    let J : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ f t - L t ≠ 0}).map
        (fun t => (t, f t - L t)))
    (∀ r : ℝ≥0, τ = (r : WithTop ℝ≥0) → 0 < r ∧ f r < 0 ∧ 0 ≤ L r) ∧
    ((∫⁻ p, if p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1 + p.2 < 0
      then ENNReal.ofReal (Real.exp (-q * (p.1 : ℝ) + c * (L p.1 + p.2)))
      else 0 ∂J) =
      if τ ≤ (H : WithTop ℝ≥0) then
        ENNReal.ofReal (Real.exp (-q * ((τ.untopD 0 : ℝ≥0) : ℝ) + c * f (τ.untopD 0)))
      else 0) := by
  classical
  dsimp only
  refine ⟨fun r hr => strict_ruin_mark f L hf0 hRight hLeft hDeparture r hr, ?_⟩
  let S : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u < 0}
  let τ := sInf S
  let B : Set ℝ≥0 := {t | 0 < t ∧ f t - L t ≠ 0}
  let μ : Measure ℝ≥0 := Measure.count.restrict B
  let A : ℝ≥0 × ℝ → ℝ≥0∞ := fun p =>
    if p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1 + p.2 < 0
    then ENNReal.ofReal (Real.exp (-q * (p.1 : ℝ) + c * (L p.1 + p.2))) else 0
  change (∫⁻ p, A p ∂(μ.map (fun t => (t, f t - L t)))) = _
  have hsec : MeasurableSet {p : ℝ≥0 × ℝ | (p.1 : WithTop ℝ≥0) ≤ τ} := by
    rcases eq_or_ne τ ⊤ with h | h
    · have hset : {p : ℝ≥0 × ℝ | (p.1 : WithTop ℝ≥0) ≤ τ} = univ := by
        ext p
        change ((p.1 : WithTop ℝ≥0) ≤ τ) ↔ True
        rw [h]
        exact iff_true_intro le_top
      rw [hset]
      exact MeasurableSet.univ
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [← ht, WithTop.coe_le_coe]
      exact measurableSet_le measurable_fst measurable_const
  have hres : Measurable (fun p : ℝ≥0 × ℝ => L p.1 + p.2) :=
    (hL.comp measurable_fst).add measurable_snd
  have hA : Measurable A := by
    have hs : MeasurableSet {p : ℝ≥0 × ℝ |
      p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1 + p.2 < 0} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (hsec.inter (measurableSet_lt hres measurable_const))
    apply Measurable.ite hs _ measurable_const
    exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)).add
        (measurable_const.mul hres))).ennreal_ofReal
  have hmap : Measurable (fun t : ℝ≥0 => (t, f t - L t)) :=
    measurable_id.prodMk (hf.sub hL)
  rw [lintegral_map hA hmap]
  have hAeq (t : ℝ≥0) :
      A (t, f t - L t) =
        if t ≤ H ∧ (t : WithTop ℝ≥0) ≤ τ ∧ f t < 0
        then ENNReal.ofReal (Real.exp (-q * (t : ℝ) + c * f t)) else 0 := by
    have hval : L t + (f t - L t) = f t := by linarith
    simp only [A, hval]
  change _ = if τ ≤ (H : WithTop ℝ≥0) then
    ENNReal.ofReal (Real.exp (-q * ((τ.untopD 0 : ℝ≥0) : ℝ) + c * f (τ.untopD 0))) else 0
  have hmin (t : ℝ≥0) (ht : f t < 0) : τ ≤ (t : WithTop ℝ≥0) := by
    have ht0 : 0 < t := pos_iff_ne_zero.mpr (fun he => (ne_of_lt ht) (he ▸ hf0))
    exact sInf_le (s := S) ⟨t, ht0, rfl, ht⟩
  by_cases hfin : τ ≤ (H : WithTop ℝ≥0)
  · have hn : τ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hfin (WithTop.coe_lt_top H))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
    have hrH : r ≤ H := WithTop.coe_le_coe.mp (hr ▸ hfin)
    obtain ⟨hr0, hrf, hrL⟩ := strict_ruin_mark f L hf0 hRight hLeft hDeparture r hr.symm
    have hB : r ∈ B := ⟨hr0, ne_of_lt (sub_neg.mpr (lt_of_lt_of_le hrf hrL))⟩
    rw [if_pos hfin, ← hr, WithTop.untopD_coe]
    have hg : (fun t => A (t, f t - L t)) =
        ({r} : Set ℝ≥0).indicator (fun _ => ENNReal.ofReal
          (Real.exp (-q * (r : ℝ) + c * f r))) := by
      funext t
      rw [hAeq, Set.indicator_apply]
      by_cases ht : t = r
      · subst t
        simp [hr, hrH, hrf]
      · have hnot : ¬(t ≤ H ∧ (t : WithTop ℝ≥0) ≤ τ ∧ f t < 0) := by
          intro h
          apply ht
          exact WithTop.coe_injective (le_antisymm (h.2.1.trans_eq hr.symm)
            (hr.trans_le (hmin t h.2.2)))
        rw [if_neg hnot, if_neg (show t ∉ ({r} : Set ℝ≥0) from ht)]
    rw [hg, lintegral_indicator_const (measurableSet_singleton r)]
    change _ * Measure.count.restrict B {r} = _
    rw [Measure.restrict_apply (measurableSet_singleton r),
      singleton_inter_of_mem hB, Measure.count_singleton, mul_one]
  · rw [if_neg hfin]
    have hg (t : ℝ≥0) : A (t, f t - L t) = 0 := by
      rw [hAeq, if_neg]
      rintro ⟨ht, _, htn⟩
      exact hfin ((hmin t htn).trans (WithTop.coe_le_coe.mpr ht))
    simp [hg]
