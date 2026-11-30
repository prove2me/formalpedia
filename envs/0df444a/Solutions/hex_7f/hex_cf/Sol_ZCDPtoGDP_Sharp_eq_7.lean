-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:30.700311+00:00
-- url     : https://prove2.me/submissions/c379ef37-68cd-4484-8039-4a7bc91bdc0c

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZG_EQ7

lemma young_real (η t x y : ℝ) (hη : 1 < η) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 < y) :
    η * t ^ (η - 1) * x ≤ x ^ η * y ^ (1 - η) + (η - 1) * t ^ η * y := by
  have hc := Real.HolderConjugate.conjExponent hη
  have hq : Real.conjExponent η = η / (η - 1) := rfl
  have hη1 : 0 < η - 1 := by linarith
  have hY := Real.young_inequality_of_nonneg (div_nonneg hx hy.le)
    (Real.rpow_nonneg ht (η - 1)) hc
  rw [hq, ← Real.rpow_mul ht, show (η - 1) * (η / (η - 1)) = η by field_simp] at hY
  rw [Real.div_rpow hx hy.le] at hY
  have e1 : y ^ (1 - η) = y / y ^ η := by
    rw [Real.rpow_sub hy, Real.rpow_one]
  have hyη : 0 < y ^ η := Real.rpow_pos_of_pos hy η
  rw [e1]
  have key : η * y * (x / y * t ^ (η - 1)) ≤ η * y * (x ^ η / y ^ η / η + t ^ η / (η / (η - 1))) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have l1 : η * y * (x / y * t ^ (η - 1)) = η * t ^ (η - 1) * x := by field_simp
  have l2 : η * y * (x ^ η / y ^ η / η + t ^ η / (η / (η - 1))) =
      x ^ η * (y / y ^ η) + (η - 1) * t ^ η * y := by
    field_simp
  linarith

lemma pt (η t : ℝ) (hη : 1 < η) (ht : 0 ≤ t) (x y : ℝ≥0∞) :
    ENNReal.ofReal (η * t ^ (η - 1)) * x ≤
      x ^ η * y ^ (1 - η) + ENNReal.ofReal ((η - 1) * t ^ η) * y := by
  have hη0 : 0 < η := by linarith
  have hneg : 1 - η < 0 := by linarith
  rcases eq_or_ne y ⊤ with hy | hy
  · rcases eq_or_lt_of_le ht with h0 | h0
    · subst h0
      rw [Real.zero_rpow (by linarith : η - 1 ≠ 0)]
      simp
    · have hB : ENNReal.ofReal ((η - 1) * t ^ η) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        have := Real.rpow_pos_of_pos h0 η
        nlinarith
      rw [hy, ENNReal.mul_top hB]
      simp
  rcases eq_or_ne x ⊤ with hx | hx
  · have h1 : y ^ (1 - η) ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      push Not
      exact ⟨fun _ => hneg.le, fun h => absurd h hy⟩
    rw [hx, ENNReal.top_rpow_of_pos hη0, ENNReal.top_mul h1]
    simp
  rcases eq_or_ne y 0 with hy0 | hy0
  · rcases eq_or_ne x 0 with hx0 | hx0
    · simp [hx0]
    · have h1 : x ^ η ≠ 0 := by
        rw [ne_eq, ENNReal.rpow_eq_zero_iff]
        push Not
        exact ⟨fun h => absurd h hx0, fun h => absurd h hx⟩
      rw [hy0, ENNReal.zero_rpow_of_neg hneg, ENNReal.mul_top h1]
      simp
  obtain ⟨x', hx', rfl⟩ : ∃ x', 0 ≤ x' ∧ x = ENNReal.ofReal x' :=
    ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hx).symm⟩
  obtain ⟨y', hy', rfl⟩ : ∃ y', 0 < y' ∧ y = ENNReal.ofReal y' :=
    ⟨y.toReal, ENNReal.toReal_pos hy0 hy, (ENNReal.ofReal_toReal hy).symm⟩
  have hη1 : 0 < η - 1 := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg hx' hη0.le, ENNReal.ofReal_rpow_of_pos hy',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (young_real η t x' y' hη ht hx' hy')

lemma scal (η : ℝ) (hη : 1 < η) (F G R : ℝ≥0∞) (hF : F ≠ ⊤) (hG : G ≠ ⊤)
    (h : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (η * t ^ (η - 1)) * F ≤ R + ENNReal.ofReal ((η - 1) * t ^ η) * G) :
    F ^ η * G ^ (1 - η) ≤ R := by
  have hη0 : 0 < η := by linarith
  have hη1 : 0 < η - 1 := by linarith
  rcases eq_or_ne R ⊤ with hR | hR
  · simp [hR]
  rcases eq_or_ne F 0 with hF0 | hF0
  · simp [hF0, ENNReal.zero_rpow_of_pos hη0]
  have hF' : 0 < F.toReal := ENNReal.toReal_pos hF0 hF
  rcases eq_or_ne G 0 with hG0 | hG0
  · exfalso
    set R' := R.toReal
    have hR' : 0 ≤ R' := ENNReal.toReal_nonneg
    set a := (R' + 1) / (η * F.toReal) with ha
    have ha0 : 0 ≤ a := by positivity
    set t := a ^ (1 / (η - 1))
    have ht : 0 ≤ t := Real.rpow_nonneg ha0 _
    have htt : t ^ (η - 1) = a := by
      rw [← Real.rpow_mul ha0, show 1 / (η - 1) * (η - 1) = 1 by field_simp, Real.rpow_one]
    have := h t ht
    rw [hG0, mul_zero, add_zero, htt, ← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_toReal hR,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hR'] at this
    have e : η * a * F.toReal = R' + 1 := by rw [ha]; field_simp
    linarith
  have hG' : 0 < G.toReal := ENNReal.toReal_pos hG0 hG
  set F' := F.toReal
  set G' := G.toReal
  set R' := R.toReal
  have hR' : 0 ≤ R' := ENNReal.toReal_nonneg
  set t := F' / G'
  have ht : 0 ≤ t := by positivity
  have := h t ht
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_toReal hG,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hR' (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_toReal hG,
    ENNReal.ofReal_rpow_of_nonneg hF'.le hη0.le, ENNReal.ofReal_rpow_of_pos hG',
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set L := F' ^ η * G' ^ (1 - η)
  have hFη : F' ^ (η - 1) = F' ^ η / F' := Real.rpow_sub_one hF'.ne' η
  have hGη : G' ^ (η - 1) = G' ^ η / G' := Real.rpow_sub_one hG'.ne' η
  have hG1 : G' ^ (1 - η) = G' / G' ^ η := by rw [Real.rpow_sub hG', Real.rpow_one]
  have hGp : 0 < G' ^ η := Real.rpow_pos_of_pos hG' η
  have e1 : t ^ (η - 1) * F' = L := by
    simp only [t, L]
    rw [Real.div_rpow hF'.le hG'.le, hFη, hGη, hG1]
    field_simp
  have e2 : t ^ η * G' = L := by
    simp only [t, L]
    rw [Real.div_rpow hF'.le hG'.le, hG1]
    field_simp
  have : η * L ≤ R' + (η - 1) * L := by
    calc η * L = η * t ^ (η - 1) * F' := by rw [← e1]; ring
      _ ≤ R' + (η - 1) * t ^ η * G' := this
      _ = R' + (η - 1) * L := by rw [← e2]; ring
  linarith

lemma integ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (w a b : Ω → ℝ≥0∞)
    (hw : Measurable w) (ha : Measurable a) (hb : Measurable b) (η : ℝ) (hη : 1 < η)
    (hF : ∫⁻ ω, a ω * w ω ∂ν ≠ ⊤) (hG : ∫⁻ ω, b ω * w ω ∂ν ≠ ⊤) :
    (∫⁻ ω, a ω * w ω ∂ν) ^ η * (∫⁻ ω, b ω * w ω ∂ν) ^ (1 - η) ≤
      ∫⁻ ω, w ω * (a ω ^ η * b ω ^ (1 - η)) ∂ν := by
  apply scal η hη _ _ _ hF hG
  intro t ht
  set A := ENNReal.ofReal (η * t ^ (η - 1))
  set B := ENNReal.ofReal ((η - 1) * t ^ η)
  calc A * ∫⁻ ω, a ω * w ω ∂ν = ∫⁻ ω, A * (a ω * w ω) ∂ν :=
        (lintegral_const_mul _ (f := fun ω => a ω * w ω) (ha.mul hw)).symm
    _ ≤ ∫⁻ ω, (w ω * (a ω ^ η * b ω ^ (1 - η)) + B * (b ω * w ω)) ∂ν := by
        apply lintegral_mono
        intro ω
        calc A * (a ω * w ω) = w ω * (A * a ω) := by ring
          _ ≤ w ω * (a ω ^ η * b ω ^ (1 - η) + B * b ω) :=
              mul_le_mul_of_nonneg_left (pt η t hη ht (a ω) (b ω)) (zero_le)
          _ = _ := by ring
    _ = ∫⁻ ω, w ω * (a ω ^ η * b ω ^ (1 - η)) ∂ν + B * ∫⁻ ω, b ω * w ω ∂ν := by
        have hm : Measurable fun ω => w ω * (a ω ^ η * b ω ^ (1 - η)) :=
          hw.mul ((ha.pow_const η).mul (hb.pow_const _))
        have hbw : Measurable fun ω => b ω * w ω := hb.mul hw
        rw [lintegral_add_left hm, lintegral_const_mul _ hbw]

lemma ofReal_int {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν)
    (f : Ω → ℝ) (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    ENNReal.ofReal (∫ ω, f ω ∂μ) = ∫⁻ ω, μ.rnDeriv ν ω * ENNReal.ofReal (f ω) ∂ν := by
  have hint : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0)]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
  have hg : Measurable fun x => ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ ν) hg]
  rfl

theorem dp {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : Ω → ℝ) (hφ : ZCDPtoGDP.Sharp.IsTest φ)
    (η : ℝ) (hη : 1 < η) :
    ZCDPtoGDP.Sharp.renyiDiv η (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂P))
      (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂Q)) ≤ ZCDPtoGDP.Sharp.renyiDiv η P Q := by
  obtain ⟨hφm, hφb⟩ := hφ
  have h0 : ∀ ω, 0 ≤ φ ω := fun ω => (hφb ω).1
  have h1 : ∀ ω, φ ω ≤ 1 := fun ω => (hφb ω).2
  have h0' : ∀ ω, 0 ≤ 1 - φ ω := fun ω => by linarith [h1 ω]
  have h1' : ∀ ω, 1 - φ ω ≤ 1 := fun ω => by linarith [h0 ω]
  have hm' : Measurable fun ω => 1 - φ ω := measurable_const.sub hφm
  have intb : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], 0 ≤ ∫ ω, φ ω ∂μ ∧ ∫ ω, φ ω ∂μ ≤ 1 ∧
      ∫ ω, (1 - φ ω) ∂μ = 1 - ∫ ω, φ ω ∂μ := by
    intro μ _
    have hint : Integrable φ μ := (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω)
    refine ⟨integral_nonneg h0, ?_, ?_⟩
    · calc ∫ ω, φ ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ := integral_mono hint (integrable_const _) h1
        _ = 1 := by simp
    · rw [integral_sub (integrable_const _) hint]; simp
  obtain ⟨hp0, hp1, hp2⟩ := intb P
  obtain ⟨hq0, hq1, hq2⟩ := intb Q
  rw [(ZCDPtoGDP.Sharp.Aux.bern_renyi _ _ η hp0 hp1 hq0 hq1 hη).2]
  unfold ZCDPtoGDP.Sharp.renyiDiv
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.2 (inv_nonneg.2 (by linarith)))
  apply ENNReal.log_le_log
  set ν := P + Q
  have hPν : P ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQν : Q ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set a := P.rnDeriv ν
  set b := Q.rnDeriv ν
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := Measure.measurable_rnDeriv _ _
  rw [← hp2, ← hq2, ofReal_int P ν hPν _ hφm h0 h1, ofReal_int Q ν hQν _ hφm h0 h1,
    ofReal_int P ν hPν _ hm' h0' h1', ofReal_int Q ν hQν _ hm' h0' h1']
  have fin : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.HaveLebesgueDecomposition ν],
      μ ≪ ν → ∀ f : Ω → ℝ, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ 1) →
      ∫⁻ ω, μ.rnDeriv ν ω * ENNReal.ofReal (f ω) ∂ν ≠ ⊤ := by
    intro μ _ _ h f hf hf0 hf1
    rw [← ofReal_int μ ν h f hf hf0 hf1]; exact ENNReal.ofReal_ne_top
  have hw : Measurable fun ω => ENNReal.ofReal (φ ω) := ENNReal.measurable_ofReal.comp hφm
  have hw' : Measurable fun ω => ENNReal.ofReal (1 - φ ω) := ENNReal.measurable_ofReal.comp hm'
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (φ ω) * (a ω ^ η * b ω ^ (1 - η)) ∂ν +
        ∫⁻ ω, ENNReal.ofReal (1 - φ ω) * (a ω ^ η * b ω ^ (1 - η)) ∂ν :=
        add_le_add (integ ν _ a b hw ha hb η hη (fin P hPν φ hφm h0 h1) (fin Q hQν φ hφm h0 h1))
          (integ ν _ a b hw' ha hb η hη (fin P hPν _ hm' h0' h1') (fin Q hQν _ hm' h0' h1'))
    _ = ∫⁻ ω, a ω ^ η * b ω ^ (1 - η) ∂ν := by
        have hm : Measurable fun ω => ENNReal.ofReal (φ ω) * (a ω ^ η * b ω ^ (1 - η)) :=
          hw.mul ((ha.pow_const η).mul (hb.pow_const _))
        rw [← lintegral_add_left hm]
        congr 1
        funext ω
        rw [← add_mul, ← ENNReal.ofReal_add (h0 ω) (h0' ω)]
        simp

end ZG_EQ7

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : Ω → ℝ) (hφ : ZCDPtoGDP.Sharp.IsTest φ)
    (η : ℝ) (hη : 1 < η) :
    ZCDPtoGDP.Sharp.renyiDiv η (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂P))
        (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂Q)) ≤ ZCDPtoGDP.Sharp.renyiDiv η P Q ∧
    ZCDPtoGDP.Sharp.renyiDiv η (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂Q))
        (ZCDPtoGDP.Sharp.bern (∫ ω, φ ω ∂P)) ≤ ZCDPtoGDP.Sharp.renyiDiv η Q P :=
  ⟨ZG_EQ7.dp P Q φ hφ η hη, ZG_EQ7.dp Q P φ hφ η hη⟩
