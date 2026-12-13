-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictRuinJumpPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:47:42.550584+00:00
-- url     : https://prove2.me/submissions/dddc6a8d-9a05-42f3-b885-117d4498d58e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_fd.hex_36.Thm_RefractedLevy2010_Bridges_strictRuinPathJump
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (h0 : 0 ≤ U 0 ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (L : ℝ≥0 → ℝ) (hLm : Measurable L)
    (Δ : ℝ≥0 → ℝ) (hΔm : Measurable Δ)
    (hLval : ∀ t > 0, L t = leftValue U t ω)
    (hΔ : ∀ t > 0, L t+Δ t = U t ω)
    (T : ℝ≥0∞) (q : ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    let NX : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Δ t ≠ 0}).map (fun t => (t,Δ t)))
    let l := lower U 0 ω
    let u := upper U a ω
    (∫⁻ p, if (p.1 : ℝ≥0∞) ≤ T ∧ (p.1 : ℝ≥0∞) ≤ min l u ∧ L p.1+p.2 < 0 then
      ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ))*f (L p.1+p.2)*g (L p.1)) else 0 ∂NX) =
      if l ≤ (T : ℝ≥0∞) ∧ l < u ∧ U l.toNNReal ω < 0 then
        ENNReal.ofReal (Real.exp (-q * l.toReal)*f (U l.toNNReal ω)*g (L l.toNNReal)) else 0 := by
  classical
  let l := lower U 0 ω
  let u := upper U a ω
  let D : Set ℝ≥0 := {t | 0 < t ∧ Δ t ≠ 0}
  let E : Set ℝ≥0 := {t | (t : ℝ≥0∞) ≤ T ∧ (t : ℝ≥0∞) ≤ min l u ∧ L t+Δ t < 0}
  let w (p : ℝ≥0 × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ))*f (L p.1+p.2)*g (L p.1))
  let W (t : ℝ≥0) := w (t,Δ t)
  have hmap : Measurable (fun t : ℝ≥0 => (t,Δ t)) := measurable_id.prodMk hΔm
  have hD : MeasurableSet D := measurableSet_Ioi.inter (measurableSet_eq_fun hΔm measurable_const).compl
  have hE : MeasurableSet E := (measurableSet_le ENNReal.continuous_coe.measurable measurable_const).inter <|
    (measurableSet_le ENNReal.continuous_coe.measurable measurable_const).inter
      (measurableSet_lt (hLm.add hΔm) measurable_const)
  have hwm : Measurable w := by
    apply Measurable.ennreal_ofReal
    refine ((((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).exp).mul
      (hf.comp ((hLm.comp measurable_fst).add measurable_snd))).mul (hg.comp (hLm.comp measurable_fst)))
  let H : ℝ≥0 × ℝ → ℝ≥0∞ := fun p =>
    if (p.1 : ℝ≥0∞) ≤ T ∧ (p.1 : ℝ≥0∞) ≤ min l u ∧ L p.1+p.2 < 0 then w p else 0
  have hH : Measurable H :=
    hwm.ite ((measurableSet_le (ENNReal.continuous_coe.measurable.comp measurable_fst) measurable_const).inter
      ((measurableSet_le (ENNReal.continuous_coe.measurable.comp measurable_fst) measurable_const).inter
        (measurableSet_lt ((hLm.comp measurable_fst).add measurable_snd) measurable_const))) measurable_const
  change ∫⁻ p,H p ∂(Measure.map (fun t : ℝ≥0 => (t,Δ t)) (Measure.count.restrict D)) = _
  rw [lintegral_map hH hmap]
  have hHE : (fun t => H (t,Δ t)) = E.indicator W := by
    funext t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht]; exact if_pos ht
    · rw [indicator_of_notMem ht]; exact if_neg ht
  rw [hHE]
  rw [lintegral_indicator hE,Measure.restrict_restrict hE]
  change (∫⁻ t in E ∩ D, W t ∂Measure.count) =
    (if l ≤ (T : ℝ≥0∞) ∧ l < u ∧ U l.toNNReal ω < 0 then
      ENNReal.ofReal (Real.exp (-q * l.toReal)*f (U l.toNNReal ω)*g (L l.toNNReal)) else 0)
  by_cases hc : l ≤ (T : ℝ≥0∞) ∧ l < u ∧ U l.toNNReal ω < 0
  · have hfin : l ≠ ⊤ := (hc.2.1.trans_le le_top).ne
    have htl : (l.toNNReal : ℝ≥0∞) = l := ENNReal.coe_toNNReal hfin
    have ht0 : 0 < l.toNNReal :=
      (RefractedLevy2010.Bridges.finiteRuinAtBoundary U ω hR h0 l.toNNReal htl.symm).2 hc.2.2
    have hm : l.toNNReal ∈ E ∩ D := by
      exact ⟨⟨htl.trans_le hc.1,
        by rw [htl]; exact le_min le_rfl hc.2.1.le, by rw [hΔ _ ht0]; exact hc.2.2⟩,
        ⟨ht0,by
          have hJ := RefractedLevy2010.Bridges.strictRuinPathJump U ω a ha hR hL l.toNNReal ht0
            (by rw [htl]; exact le_min le_rfl hc.2.1.le) hc.2.2
          have HD := hΔ _ ht0
          rw [hLval _ ht0] at HD
          linarith [hJ.2.2.2]⟩⟩
    have heq : E ∩ D = {l.toNNReal} := by
      ext t
      constructor
      · rintro ⟨he,hd⟩
        have hN : U t ω < 0 := (hΔ t hd.1) ▸ he.2.2
        have hJ := RefractedLevy2010.Bridges.strictRuinPathJump U ω a ha hR hL t hd.1 he.2.1 hN
        exact ENNReal.coe_inj.mp (hJ.1.symm.trans htl.symm)
      · intro ht
        simpa only [mem_singleton_iff.mp ht] using hm
    rw [heq,Measure.restrict_singleton,Measure.count_singleton,one_smul,lintegral_dirac _ _,if_pos hc]
    have hdlt : l.toReal = (l.toNNReal : ℝ) := rfl
    dsimp only [W,w]
    rw [hΔ _ ht0,hdlt]
  · have heq : E ∩ D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨he,hd⟩
      have hN : U t ω < 0 := (hΔ t hd.1) ▸ he.2.2
      have hJ := RefractedLevy2010.Bridges.strictRuinPathJump U ω a ha hR hL t hd.1 he.2.1 hN
      apply hc
      rw [show l = (t : ℝ≥0∞) from hJ.1,ENNReal.toNNReal_coe]
      exact ⟨he.1,hJ.2.1,hN⟩
    simp [heq,hc]
