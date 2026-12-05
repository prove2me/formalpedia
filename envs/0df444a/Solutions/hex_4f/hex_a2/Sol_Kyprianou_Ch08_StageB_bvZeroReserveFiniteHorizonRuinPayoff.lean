-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvZeroReserveFiniteHorizonRuinPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:43:16.546675+00:00
-- url     : https://prove2.me/submissions/39a7b593-98c2-4e25-950b-0697c7932733

import Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
import Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReserveUniqueStoppedRuinJump
import Theorems.hex_1c.hex_08.Thm_Kyprianou_Ch08_StageB_markedProductIntegralOfClockAgreement
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Finite-time exponential ruin reward for a positive-drift,
    bounded-variation spectrally negative Lévy process. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) [SFinite X.ν]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (hY : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2)) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {t | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X.X u w < 0}
    let L : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun u => X.X u p.2) p.1
    Measurable[F.rightCont.predictable] L →
    MeasurableSet[F.rightCont.predictable]
      {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} →
    ∀ (q c : ℝ) (H : ℝ≥0),
      (∫⁻ w, if τ w ≤ (H : WithTop ℝ≥0) then
          ENNReal.ofReal (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
            c * X.X ((τ w).untopD 0) w)) else 0 ∂P) =
      ∫⁻ t in Iic H,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
        (∫⁻ w, if (t : WithTop ℝ≥0) ≤ τ w then
            ∫⁻ z in Iio (-L (t,w)), ENNReal.ofReal (Real.exp (c * (L (t,w) + z))) ∂X.ν
          else 0 ∂P)
        ∂(((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal) := by
  classical
  intro τ L hL hSurv q c H
  let ν := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal
  let Z : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => L p.1 + p.2
  let G : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞ := fun p =>
    if (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ Z p < 0 then
      ENNReal.ofReal (Real.exp (-q * (p.1.1 : ℝ) + c * Z p)) else 0
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun w =>
    ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t w - L (t,w) ≠ 0}).map
      (fun t => (t, X.X t w - L (t,w))))
  have hTime : Measurable[(F.rightCont.predictable)] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro t
    have hs : Prod.fst ⁻¹' Ioi t = Ioi t ×ˢ (univ : Set Ω) := by
      ext p
      simp
    rw [hs]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hZ : Measurable[(F.rightCont.predictable).prod inferInstance] Z :=
    (hL.comp measurable_fst).add measurable_snd
  have hG : Measurable[(F.rightCont.predictable).prod inferInstance] G := by
    have hset : MeasurableSet[(F.rightCont.predictable).prod inferInstance]
        {p : (ℝ≥0 × Ω) × ℝ | (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ Z p < 0} :=
      (hSurv.preimage measurable_fst).inter (measurableSet_lt hZ measurable_const)
    apply Measurable.ite hset _ measurable_const
    exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul
        (measurable_coe_nnreal_real.comp (hTime.comp measurable_fst))).add
          (measurable_const.mul hZ))).ennreal_ofReal
  have hP_le : (F.rightCont.predictable) ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    avram_p3_b_bvjump_original_predictable_le_product_space F
  have hProdLe : (F.rightCont.predictable).prod (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × ℝ)) := by
    change (F.rightCont.predictable).comap Prod.fst ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd ≤ _
    exact sup_le_sup (MeasurableSpace.comap_mono hP_le) le_rfl
  have hGa : Measurable G := hG.mono hProdLe le_rfl
  have hLa : Measurable L := hL.mono hP_le le_rfl
  have hLeft (w : Ω) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun s => X.X s w) (𝓝[<] t) (𝓝 (L (t,w))) :=
    tendsto_leftLim_of_tendsto (X.leftLim w t ht)
  have hPay :
      (∫⁻ w, if τ w ≤ (H : WithTop ℝ≥0) then
          ENNReal.ofReal (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
            c * X.X ((τ w).untopD 0) w)) else 0 ∂P) =
      ∫⁻ w, ∫⁻ p in Iic H ×ˢ (univ : Set ℝ), G ((p.1,w),p.2) ∂(NX w) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [Kyprianou.Ch04.exercise41PositiveDepartureV7 P F X hBV hd] with w hdep
    have hw : Measurable (fun t : ℝ≥0 => (t,w)) :=
      measurable_id.prodMk measurable_const
    have hdet := (bvZeroReserveUniqueStoppedRuinJump
      (fun t => X.X t w) (fun t => L (t,w))
      (hY.comp hw) (hLa.comp hw) (X.X_zero w)
      (X.rightCont w) (hLeft w) hdep q c H).2
    rw [← hdet, ← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    apply lintegral_congr
    intro p
    by_cases hp : p.1 ≤ H
    · have hm : p ∈ Iic H ×ˢ (univ : Set ℝ) := ⟨hp, trivial⟩
      rw [Set.indicator_of_mem hm]
      change (if p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ w ∧ L (p.1,w) + p.2 < 0
        then _ else _) = _
      simp only [hp, true_and, G, Z]
    · have hm : p ∉ Iic H ×ˢ (univ : Set ℝ) := fun h => hp h.1
      rw [Set.indicator_of_notMem hm]
      exact if_neg (fun h => hp h.1)
  obtain ⟨μ, _, hμ, hcomp⟩ := originalLevyNonnegativeStoppedMarkCompensation X H
  have hcompG := hcomp G hG
  have htrans := markedProductIntegralOfClockAgreement (F.rightCont.predictable) inferInstance hP_le
    μ ((((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal).prod P)
    (X.ν.restrict (Iio 0)) hμ G hG
  have hneg : X.ν.restrict (Iio 0) = X.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    have hs : {a : ℝ | a ∉ Iio 0} = Ici 0 := by ext z; simp
    rw [hs]
    exact X.ν_Ici
  have hνH : ν.restrict (Iic H) =
      ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal :=
    positivePhysicalClockAtomlessAndFiniteRestriction.2 H
  rw [hPay]
  change (∫⁻ w, ∫⁻ p in Iic H ×ˢ (univ : Set ℝ), G ((p.1,w),p.2) ∂(NX w) ∂P) = _
  rw [hcompG, htrans, hneg, ← hνH]
  rw [lintegral_prod _ hGa.aemeasurable]
  have hinner : Measurable (fun p : ℝ≥0 × Ω => ∫⁻ z, G (p,z) ∂X.ν) :=
    hGa.lintegral_prod_right' (ν := X.ν)
  rw [lintegral_prod _ hinner.aemeasurable]
  apply lintegral_congr
  intro t
  have hk : Measurable (fun w : Ω =>
      if (t : WithTop ℝ≥0) ≤ τ w then
        ∫⁻ z in Iio (-L (t,w)), ENNReal.ofReal (Real.exp (c * (L (t,w) + z))) ∂X.ν
      else 0) := by
    let g₀ : Ω × ℝ → ℝ≥0∞ := fun p =>
      if (t : WithTop ℝ≥0) ≤ τ p.1 ∧ L (t,p.1) + p.2 < 0
      then ENNReal.ofReal (Real.exp (c * (L (t,p.1) + p.2))) else 0
    have hW : Measurable (fun p : Ω × ℝ => L (t,p.1) + p.2) :=
      (hLa.comp (measurable_const.prodMk measurable_fst)).add measurable_snd
    have hS : MeasurableSet {w : Ω | (t : WithTop ℝ≥0) ≤ τ w} :=
      (hP_le _ hSurv).preimage (measurable_const.prodMk measurable_id)
    have hg₀ : Measurable g₀ :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hW)).ennreal_ofReal).ite
        ((hS.preimage measurable_fst).inter (measurableSet_lt hW measurable_const))
        measurable_const
    convert hg₀.lintegral_prod_right' (ν := X.ν) using 1
    funext w
    by_cases hw : (t : WithTop ℝ≥0) ≤ τ w
    · rw [if_pos hw, ← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr
      intro z
      have hl : L (t,w) + z < 0 ↔ z < -L (t,w) := by constructor <;> intro h <;> linarith
      by_cases hz : z < -L (t,w)
      · simp only [g₀, Set.indicator_of_mem (show z ∈ Iio (-L (t,w)) from hz), if_pos (And.intro hw (hl.2 hz))]
      · have hneg₀ : ¬ ((t : WithTop ℝ≥0) ≤ τ w ∧ L (t,w) + z < 0) :=
          fun h => hz (hl.1 h.2)
        simp only [g₀, Set.indicator_of_notMem (show z ∉ Iio (-L (t,w)) from hz), if_neg hneg₀]
    · rw [if_neg hw]
      have h0 : (fun z => g₀ (w,z)) = 0 := by
        funext z
        have hn : ¬ ((t : WithTop ℝ≥0) ≤ τ w ∧ L (t,w) + z < 0) := fun h => hw h.1
        exact if_neg hn
      rw [h0]
      change _ = ∫⁻ z, (0 : ℝ≥0∞) ∂X.ν
      simp
  rw [← lintegral_const_mul _ hk]
  apply lintegral_congr
  intro w
  by_cases hw : (t : WithTop ℝ≥0) ≤ τ w
  · rw [if_pos hw, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_const_mul _]
    · apply lintegral_congr
      intro z
      have hl : L (t,w) + z < 0 ↔ z < -L (t,w) := by constructor <;> intro h <;> linarith
      by_cases hz : z < -L (t,w)
      · simp only [G, Z, Set.indicator_of_mem (show z ∈ Iio (-L (t,w)) from hz), if_pos (And.intro hw (hl.2 hz)),
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg (-q * (t : ℝ)))]
      · have hneg₀ : ¬ ((t : WithTop ℝ≥0) ≤ τ w ∧ L (t,w) + z < 0) :=
          fun h => hz (hl.1 h.2)
        simp only [G, Z, Set.indicator_of_notMem (show z ∉ Iio (-L (t,w)) from hz), if_neg hneg₀, mul_zero]
    · exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.add measurable_id))).ennreal_ofReal.indicator
          measurableSet_Iio
  · rw [if_neg hw, mul_zero]
    have h0 : (fun z => G ((t,w),z)) = 0 := by
      funext z
      have hn : ¬ ((t : WithTop ℝ≥0) ≤ τ w ∧ L (t,w) + z < 0) := fun h => hw h.1
      exact if_neg hn
    rw [h0]
    change (∫⁻ z, (0 : ℝ≥0∞) ∂X.ν) = _
    simp
