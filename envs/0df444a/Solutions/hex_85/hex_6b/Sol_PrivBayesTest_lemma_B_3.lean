-- Prove2me | solution 1 for PrivBayesTest.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:15:41.089191+00:00
-- url     : https://prove2.me/submissions/37911d9f-ad26-480e-9f37-13e5b2dfa610

import Mathlib
import Definitions.hex_be.hex_99.Def_PrivBayesTest_chernoff

section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.KL

/-- `-α log A - (1-α) log B = -log (A^α B^(1-α))`. -/
lemma neg_log_combo (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (A B : ℝ≥0∞) (hA : A ≠ 0) (hB : B ≠ 0) :
    -((α : ℝ) : EReal) * ENNReal.log A - ((1 - α : ℝ) : EReal) * ENNReal.log B
      = -ENNReal.log (A ^ α * B ^ (1 - α)) := by
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow, EReal.neg_mul]
  have h1 : ((α : ℝ) : EReal) * ENNReal.log A ≠ ⊥ := by
    have : ENNReal.log A ≠ ⊥ := by simpa [ENNReal.log_eq_bot_iff] using hA
    revert this
    induction ENNReal.log A using EReal.rec with
    | bot => simp
    | coe x => intro _; rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => intro _; rw [EReal.coe_mul_top_of_pos hα.1]; exact top_ne_bot
  have h2 : ((1 - α : ℝ) : EReal) * ENNReal.log B ≠ ⊥ := by
    have : ENNReal.log B ≠ ⊥ := by simpa [ENNReal.log_eq_bot_iff] using hB
    revert this
    induction ENNReal.log B using EReal.rec with
    | bot => simp
    | coe x => intro _; rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => intro _; rw [EReal.coe_mul_top_of_pos hα1]; exact top_ne_bot
  rw [EReal.neg_add (Or.inl h1) (Or.inr h2)]

section Setup

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

lemma acP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q

lemma acQ : Q ≪ P + Q := by
  rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P

lemma leP : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ≤ 1 :=
  Measure.rnDeriv_le_one_of_le (Measure.le_add_right le_rfl)

lemma leQ : ∀ᵐ x ∂(P + Q), Q.rnDeriv (P + Q) x ≤ 1 :=
  Measure.rnDeriv_le_one_of_le (Measure.le_add_left le_rfl)

lemma affinity_le (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    affinity α P Q ≤ (P + Q) Set.univ := by
  unfold affinity
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  rw [← lintegral_one]
  refine lintegral_mono_ae ?_
  filter_upwards [leP P Q, leQ P Q] with x h1 h2
  calc _ ≤ (1 : ℝ≥0∞) * 1 :=
        mul_le_mul' (ENNReal.rpow_le_one h1 hα.1.le) (ENNReal.rpow_le_one h2 hα1.le)
    _ = 1 := one_mul 1

lemma affinity_ne_top (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : affinity α P Q ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top _ _) (affinity_le P Q α hα)

lemma abs_log_mul_rpow_le (u a : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 < a) :
    u ^ a * |Real.log u| ≤ 1 / a := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [← h, ha.le]
  · have := Real.abs_log_mul_self_rpow_lt u a h hu1 ha
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h _), mul_comm] at this
    exact this.le

/-- the lower bound, for an arbitrary `R`. -/
lemma neg_log_affinity_le (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (R : Measure X)
    [IsProbabilityMeasure R] :
    -ENNReal.log (affinity α P Q) ≤
      ((ENNReal.ofReal α * klDiv R P + ENNReal.ofReal (1 - α) * klDiv R Q : ENNReal) : EReal) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have h0 : ENNReal.ofReal α ≠ 0 := by simpa using hα0
  have h1 : ENNReal.ofReal (1 - α) ≠ 0 := by simpa using hα1
  by_cases hK1 : klDiv R P = ⊤
  · rw [hK1, ENNReal.mul_top h0, top_add]; exact le_top
  by_cases hK2 : klDiv R Q = ⊤
  · rw [hK2, ENNReal.mul_top h1, add_top]; exact le_top
  obtain ⟨hRP, hi1⟩ := klDiv_ne_top_iff.1 hK1
  obtain ⟨hRQ, hi2⟩ := klDiv_ne_top_iff.1 hK2
  set ρ := P + Q with hρ
  set p := P.rnDeriv ρ with hp
  set q := Q.rnDeriv ρ with hq
  have hpm : Measurable p := Measure.measurable_rnDeriv _ _
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  set w : X → ℝ≥0∞ := fun x => p x ^ α * q x ^ (1 - α) with hw
  have hwm : Measurable w := (hpm.pow_const _).mul (hqm.pow_const _)
  set ν := ρ.withDensity w with hν
  have hZ : ν Set.univ = affinity α P Q := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  haveI : IsFiniteMeasure ν := ⟨by rw [hZ]; exact (affinity_ne_top P Q α hα).lt_top⟩
  have hRρ : R ≪ ρ := hRP.trans (acP P Q)
  have eP : R.rnDeriv P * p =ᵐ[ρ] R.rnDeriv ρ := Measure.rnDeriv_mul_rnDeriv hRP
  have eQ : R.rnDeriv Q * q =ᵐ[ρ] R.rnDeriv ρ := Measure.rnDeriv_mul_rnDeriv hRQ
  have hrpos : ∀ᵐ x ∂(R), 0 < R.rnDeriv ρ x := Measure.rnDeriv_pos hRρ
  have hrtop : ∀ᵐ x ∂(R), R.rnDeriv ρ x < ⊤ := hRρ.ae_le (Measure.rnDeriv_lt_top R ρ)
  have hwpos : ∀ᵐ x ∂(R), p x ≠ 0 ∧ q x ≠ 0 := by
    filter_upwards [hRρ.ae_le eP, hRρ.ae_le eQ, hrpos] with x h2 h3 h4
    simp only [Pi.mul_apply] at h2 h3
    constructor
    · intro h; rw [h, mul_zero] at h2; exact h4.ne h2
    · intro h; rw [h, mul_zero] at h3; exact h4.ne h3
  have hple : ∀ᵐ x ∂(R), p x ≤ 1 ∧ q x ≤ 1 := hRρ.ae_le ((leP P Q).and (leQ P Q))
  have hRν : R ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [hν, withDensity_apply_eq_zero hwm] at h
    have h' : R ({x | w x ≠ 0} ∩ s) = 0 := hRρ h
    have hz : R {x | w x = 0} = 0 := by
      have : ∀ᵐ x ∂(R), w x ≠ 0 := by
        filter_upwards [hwpos, hple] with x hx hy
        have a1 : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy.1
        have a2 : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy.2
        simp only [hw, ne_eq, mul_eq_zero, not_or, ENNReal.rpow_eq_zero_iff]
        simp [hx.1, hx.2, a1, a2]
      simpa [ae_iff] using this
    refine measure_mono_null (t := ({x | w x ≠ 0} ∩ s) ∪ {x | w x = 0}) (fun x hx => ?_)
      (measure_union_null h' hz)
    by_cases hx0 : w x = 0
    · exact Or.inr hx0
    · exact Or.inl ⟨hx0, hx⟩
  have eν : R.rnDeriv ν * ν.rnDeriv ρ =ᵐ[ρ] R.rnDeriv ρ := Measure.rnDeriv_mul_rnDeriv hRν
  have eν' : ν.rnDeriv ρ =ᵐ[ρ] w := Measure.rnDeriv_withDensity ρ hwm
  have hllr : llr R ν =ᵐ[R] fun x => α * llr R P x + (1 - α) * llr R Q x := by
    filter_upwards [hRρ.ae_le eP, hRρ.ae_le eQ, hRρ.ae_le eν, hRρ.ae_le eν', hrpos, hrtop,
      hwpos, hple] with x h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Pi.mul_apply] at h2 h3 h4
    rw [h5] at h4
    have pt : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h9.1
    have qt : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h9.2
    have pr : 0 < (p x).toReal := ENNReal.toReal_pos h8.1 pt
    have qr : 0 < (q x).toReal := ENNReal.toReal_pos h8.2 qt
    have rr : 0 < (R.rnDeriv ρ x).toReal := ENNReal.toReal_pos h6.ne' h7.ne
    have a1 : (R.rnDeriv P x).toReal = (R.rnDeriv ρ x).toReal / (p x).toReal := by
      rw [← h2, ENNReal.toReal_mul]; field_simp
    have a2 : (R.rnDeriv Q x).toReal = (R.rnDeriv ρ x).toReal / (q x).toReal := by
      rw [← h3, ENNReal.toReal_mul]; field_simp
    have wr : (w x).toReal = (p x).toReal ^ α * (q x).toReal ^ (1 - α) := by
      simp only [hw]
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
    have wpos : 0 < (w x).toReal := by
      rw [wr]; exact mul_pos (Real.rpow_pos_of_pos pr _) (Real.rpow_pos_of_pos qr _)
    have a3 : (R.rnDeriv ν x).toReal = (R.rnDeriv ρ x).toReal / (w x).toReal := by
      rw [← h4, ENNReal.toReal_mul]; field_simp
    simp only [llr, a1, a2, a3]
    rw [Real.log_div rr.ne' wpos.ne', Real.log_div rr.ne' pr.ne', Real.log_div rr.ne' qr.ne', wr,
      Real.log_mul (Real.rpow_pos_of_pos pr _).ne' (Real.rpow_pos_of_pos qr _).ne',
      Real.log_rpow pr, Real.log_rpow qr]
    ring
  have hiν : Integrable (llr R ν) R := by
    rw [integrable_congr hllr]
    exact (hi1.const_mul α).add (hi2.const_mul (1 - α))
  have key := integral_llr_add_mul_log_nonneg hRν hiν
  simp only [probReal_univ, one_mul] at key
  rw [integral_congr_ae hllr, integral_add (hi1.const_mul α) (hi2.const_mul (1 - α)),
    integral_const_mul, integral_const_mul] at key
  have hK1r : (klDiv R P).toReal = ∫ x, llr R P x ∂(R) := toReal_klDiv_of_measure_eq hRP (by simp)
  have hK2r : (klDiv R Q).toReal = ∫ x, llr R Q x ∂(R) := toReal_klDiv_of_measure_eq hRQ (by simp)
  rw [← hK1r, ← hK2r] at key
  have hZ0 : affinity α P Q ≠ 0 := by
    rw [← hZ]
    intro h
    have : ν = 0 := Measure.measure_univ_eq_zero.1 h
    rw [this] at hRν
    have := Measure.absolutelyContinuous_zero_iff.1 hRν
    exact IsProbabilityMeasure.ne_zero R this
  have hZr : 0 < (affinity α P Q).toReal := ENNReal.toReal_pos hZ0 (affinity_ne_top P Q α hα)
  have hlog : ENNReal.log (affinity α P Q) = ((Real.log (affinity α P Q).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (affinity_ne_top P Q α hα)]
    exact ENNReal.log_ofReal_of_pos hZr
  rw [measureReal_def, hZ] at key
  have hfin : ENNReal.ofReal α * klDiv R P + ENNReal.ofReal (1 - α) * klDiv R Q
      = ENNReal.ofReal (α * (klDiv R P).toReal + (1 - α) * (klDiv R Q).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg hα0.le ENNReal.toReal_nonneg)
      (mul_nonneg hα1.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hα0.le,
      ENNReal.ofReal_mul hα1.le, ENNReal.ofReal_toReal hK1, ENNReal.ofReal_toReal hK2]
  rw [hfin, hlog, EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg
    (mul_nonneg hα0.le ENNReal.toReal_nonneg) (mul_nonneg hα1.le ENNReal.toReal_nonneg)),
    ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- the minimizer. -/
lemma exists_attain (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hZ0 : affinity α P Q ≠ 0) :
    ∃ R : ProbabilityMeasure X,
      ((ENNReal.ofReal α * klDiv (R : Measure X) P
        + ENNReal.ofReal (1 - α) * klDiv (R : Measure X) Q : ENNReal) : EReal)
        ≤ -ENNReal.log (affinity α P Q) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have hZt := affinity_ne_top P Q α hα
  set ρ := P + Q with hρ
  set p := P.rnDeriv ρ with hp
  set q := Q.rnDeriv ρ with hq
  have hpm : Measurable p := Measure.measurable_rnDeriv _ _
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  set w : X → ℝ≥0∞ := fun x => p x ^ α * q x ^ (1 - α) with hw
  have hwm : Measurable w := (hpm.pow_const _).mul (hqm.pow_const _)
  set Z := affinity α P Q with hZ
  set R := Z⁻¹ • ρ.withDensity w with hR
  have hZi : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
  have hZi0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZt
  haveI : IsProbabilityMeasure R := ⟨by
    rw [hR, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZ0 hZt⟩
  have hRd : R = ρ.withDensity (fun x => Z⁻¹ * w x) := by
    rw [hR, ← withDensity_smul _ hwm]; rfl
  have hRρ : R ≪ ρ := by rw [hRd]; exact withDensity_absolutelyContinuous _ _
  have hple : ∀ᵐ x ∂ρ, p x ≤ 1 ∧ q x ≤ 1 := (leP P Q).and (leQ P Q)
  have er : R.rnDeriv ρ =ᵐ[ρ] fun x => Z⁻¹ * w x := by
    rw [hRd]; exact Measure.rnDeriv_withDensity ρ (hwm.const_mul _)
  -- absolute continuity
  have hac : ∀ (S : Measure X) [IsProbabilityMeasure S], S ≪ ρ →
      (∀ x, S.rnDeriv ρ x = 0 → w x = 0) → R ≪ S := by
    intro S _ hS h
    have hSd : ρ.withDensity (S.rnDeriv ρ) = S := Measure.withDensity_rnDeriv_eq S ρ hS
    have : ρ.withDensity (fun x => Z⁻¹ * w x) ≪ ρ.withDensity (S.rnDeriv ρ) := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)] at h0
      rw [withDensity_apply_eq_zero (hwm.const_mul _)]
      refine measure_mono_null (s := {x | Z⁻¹ * w x ≠ 0} ∩ s) (t := {x | S.rnDeriv ρ x ≠ 0} ∩ s)
        (fun x hx => ⟨fun hS0 => hx.1 ?_, hx.2⟩) h0
      rw [h x hS0, mul_zero]
    rw [hSd, ← hRd] at this
    exact this
  have hRP : R ≪ P := hac P (acP P Q) fun x hx => by
    simp only [hw]
    rw [show p x = 0 from hx, ENNReal.zero_rpow_of_pos hα0, zero_mul]
  have hRQ : R ≪ Q := hac Q (acQ P Q) fun x hx => by
    simp only [hw]
    rw [show q x = 0 from hx, ENNReal.zero_rpow_of_pos hα1, mul_zero]
  have eP : R.rnDeriv P * p =ᵐ[ρ] R.rnDeriv ρ := Measure.rnDeriv_mul_rnDeriv hRP
  have eQ : R.rnDeriv Q * q =ᵐ[ρ] R.rnDeriv ρ := Measure.rnDeriv_mul_rnDeriv hRQ
  set F : X → ℝ := fun x => Real.log (q x).toReal - Real.log (p x).toReal with hF
  have hFm : Measurable F :=
    (Real.measurable_log.comp hqm.ennreal_toReal).sub (Real.measurable_log.comp hpm.ennreal_toReal)
  have hrpos : ∀ᵐ x ∂(R), 0 < R.rnDeriv ρ x := Measure.rnDeriv_pos hRρ
  have hllr : ∀ᵐ x ∂(R), llr R P x = -Real.log Z.toReal + (1 - α) * F x ∧
      llr R Q x = -Real.log Z.toReal - α * F x := by
    filter_upwards [hRρ.ae_le eP, hRρ.ae_le eQ, hRρ.ae_le er, hRρ.ae_le hple, hrpos]
      with x h2 h3 h4 h5 h6
    simp only [Pi.mul_apply] at h2 h3
    have p0 : p x ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact h6.ne h2
    have q0 : q x ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact h6.ne h3
    have pt : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h5.1
    have qt : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h5.2
    have pr : 0 < (p x).toReal := ENNReal.toReal_pos p0 pt
    have qr : 0 < (q x).toReal := ENNReal.toReal_pos q0 qt
    have Zr : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZt
    have wr : (w x).toReal = (p x).toReal ^ α * (q x).toReal ^ (1 - α) := by
      simp only [hw]
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
    have wpos : 0 < (w x).toReal := by
      rw [wr]; exact mul_pos (Real.rpow_pos_of_pos pr _) (Real.rpow_pos_of_pos qr _)
    have rr : (R.rnDeriv ρ x).toReal = Z.toReal⁻¹ * (w x).toReal := by
      rw [h4, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have rpos : 0 < (R.rnDeriv ρ x).toReal := by
      rw [rr]; exact mul_pos (inv_pos.2 Zr) wpos
    have a1 : (R.rnDeriv P x).toReal = (R.rnDeriv ρ x).toReal / (p x).toReal := by
      rw [← h2, ENNReal.toReal_mul]; field_simp
    have a2 : (R.rnDeriv Q x).toReal = (R.rnDeriv ρ x).toReal / (q x).toReal := by
      rw [← h3, ENNReal.toReal_mul]; field_simp
    have lr : Real.log (R.rnDeriv ρ x).toReal = -Real.log Z.toReal
        + (α * Real.log (p x).toReal + (1 - α) * Real.log (q x).toReal) := by
      rw [rr, Real.log_mul (inv_pos.2 Zr).ne' wpos.ne', Real.log_inv, wr,
        Real.log_mul (Real.rpow_pos_of_pos pr _).ne' (Real.rpow_pos_of_pos qr _).ne',
        Real.log_rpow pr, Real.log_rpow qr]
    simp only [llr, a1, a2, hF]
    rw [Real.log_div rpos.ne' pr.ne', Real.log_div rpos.ne' qr.ne', lr]
    constructor <;> ring
  have hFi : Integrable F R := by
    rw [hRd, integrable_withDensity_iff_integrable_smul' (hwm.const_mul _)
      (by
        filter_upwards [hple] with x h5
        have a1 : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h5.1
        have a2 : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h5.2
        exact ENNReal.mul_lt_top hZi.lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hα0.le a1) (ENNReal.rpow_lt_top_of_nonneg hα1.le a2)))]
    refine Integrable.of_bound (((hwm.const_mul _).ennreal_toReal.smul hFm).aestronglyMeasurable)
      (Z.toReal⁻¹ * (1 / α + 1 / (1 - α))) ?_
    filter_upwards [hple] with x h5
    have u0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have v0 : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
    have u1 : (p x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h5.1
    have v1 : (q x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h5.2
    have wr : (Z⁻¹ * w x).toReal
        = Z.toReal⁻¹ * ((p x).toReal ^ α * (q x).toReal ^ (1 - α)) := by
      simp only [hw]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_rpow,
        ENNReal.toReal_rpow]
    have ha := Real.rpow_nonneg u0 α
    have hb := Real.rpow_nonneg v0 (1 - α)
    have ha1 : (p x).toReal ^ α ≤ 1 := Real.rpow_le_one u0 u1 hα0.le
    have hb1 : (q x).toReal ^ (1 - α) ≤ 1 := Real.rpow_le_one v0 v1 hα1.le
    have B1 := abs_log_mul_rpow_le _ α u0 u1 hα0
    have B2 := abs_log_mul_rpow_le _ (1 - α) v0 v1 hα1
    have hZr : 0 ≤ Z.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, wr,
      abs_of_nonneg (mul_nonneg hZr (mul_nonneg ha hb)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hZr
    have htri : |F x| ≤ |Real.log (q x).toReal| + |Real.log (p x).toReal| := by
      simp only [hF]; exact abs_sub _ _
    calc (p x).toReal ^ α * (q x).toReal ^ (1 - α) * |F x|
        ≤ (p x).toReal ^ α * (q x).toReal ^ (1 - α)
            * (|Real.log (q x).toReal| + |Real.log (p x).toReal|) :=
          mul_le_mul_of_nonneg_left htri (mul_nonneg ha hb)
      _ = (p x).toReal ^ α * ((q x).toReal ^ (1 - α) * |Real.log (q x).toReal|)
            + (q x).toReal ^ (1 - α) * ((p x).toReal ^ α * |Real.log (p x).toReal|) := by ring
      _ ≤ 1 * (1 / (1 - α)) + 1 * (1 / α) :=
          add_le_add (mul_le_mul ha1 B2 (mul_nonneg hb (abs_nonneg _)) zero_le_one)
            (mul_le_mul hb1 B1 (mul_nonneg ha (abs_nonneg _)) zero_le_one)
      _ = 1 / α + 1 / (1 - α) := by ring
  have h1 : llr R P =ᵐ[R] fun x => -Real.log Z.toReal + (1 - α) * F x :=
    hllr.mono fun x h => h.1
  have h2 : llr R Q =ᵐ[R] fun x => -Real.log Z.toReal - α * F x :=
    hllr.mono fun x h => h.2
  have hi1 : Integrable (llr R P) R := by
    rw [integrable_congr h1]; exact (integrable_const _).add (hFi.const_mul _)
  have hi2 : Integrable (llr R Q) R := by
    rw [integrable_congr h2]; exact (integrable_const _).sub (hFi.const_mul _)
  have v1 : (klDiv R P).toReal = -Real.log Z.toReal + (1 - α) * ∫ x, F x ∂(R) := by
    rw [toReal_klDiv_of_measure_eq hRP (by simp), integral_congr_ae h1,
      integral_add (integrable_const _) (hFi.const_mul _), integral_const_mul]
    simp
  have v2 : (klDiv R Q).toReal = -Real.log Z.toReal - α * ∫ x, F x ∂(R) := by
    rw [toReal_klDiv_of_measure_eq hRQ (by simp), integral_congr_ae h2,
      integral_sub (integrable_const _) (hFi.const_mul _), integral_const_mul]
    simp
  have hK1 := klDiv_ne_top hRP hi1
  have hK2 := klDiv_ne_top hRQ hi2
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZt
  have hlog : ENNReal.log Z = ((Real.log Z.toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hZt]
    exact ENNReal.log_ofReal_of_pos hZr
  have hfin : ENNReal.ofReal α * klDiv R P + ENNReal.ofReal (1 - α) * klDiv R Q
      = ENNReal.ofReal (α * (klDiv R P).toReal + (1 - α) * (klDiv R Q).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg hα0.le ENNReal.toReal_nonneg)
      (mul_nonneg hα1.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hα0.le,
      ENNReal.ofReal_mul hα1.le, ENNReal.ofReal_toReal hK1, ENNReal.ofReal_toReal hK2]
  refine ⟨⟨R, inferInstance⟩, ?_⟩
  show ((ENNReal.ofReal α * klDiv R P + ENNReal.ofReal (1 - α) * klDiv R Q : ENNReal) : EReal) ≤ _
  rw [hfin, hlog, EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg
    (mul_nonneg hα0.le ENNReal.toReal_nonneg) (mul_nonneg hα1.le ENNReal.toReal_nonneg)),
    ← EReal.coe_neg, EReal.coe_le_coe_iff, v1, v2]
  exact le_of_eq (by ring)

/-- integral against `P` as an integral against `P + Q`. -/
lemma lintegral_eq_rho (S ρ : Measure X) [SigmaFinite S] [SigmaFinite ρ] (h : S ≪ ρ)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂S = ∫⁻ x, S.rnDeriv ρ x * f x ∂ρ :=
  (lintegral_rnDeriv_mul h hf.aemeasurable).symm

lemma holder_le (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (g : X → ℝ) (hg : Measurable g) :
    affinity α P Q ≤ (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g x)) ∂P) ^ α
      * (∫⁻ x, ENNReal.ofReal (Real.exp (α * g x)) ∂Q) ^ (1 - α) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have m1 : Measurable (fun x => ENNReal.ofReal (Real.exp ((α - 1) * g x))) :=
    (measurable_const.mul hg).exp.ennreal_ofReal
  have m2 : Measurable (fun x => ENNReal.ofReal (Real.exp (α * g x))) :=
    (measurable_const.mul hg).exp.ennreal_ofReal
  rw [lintegral_eq_rho P (P + Q) (acP P Q) _ m1, lintegral_eq_rho Q (P + Q) (acQ P Q) _ m2]
  refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le
    ((Measure.measurable_rnDeriv _ _).mul m1).aemeasurable
    ((Measure.measurable_rnDeriv _ _).mul m2).aemeasurable hα0.le hα1.le (by ring))
  unfold affinity
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_nonneg _ _ hα1.le]
  have e : ENNReal.ofReal (Real.exp ((α - 1) * g x)) ^ α
      * ENNReal.ofReal (Real.exp (α * g x)) ^ (1 - α) = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
      ← Real.exp_mul, ← Real.exp_add]
    have : (α - 1) * g x * α + α * g x * (1 - α) = 0 := by ring
    rw [this]; simp
  rw [mul_mul_mul_comm, e, mul_one]

/-- clipped log ratio -/
noncomputable def clipG (u v : ℝ) (N : ℝ) : ℝ :=
  if u = 0 then -N else if v = 0 then N else max (-N) (min N (Real.log u - Real.log v))

lemma tendsto_clip (α u v : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ => u * Real.exp ((α - 1) * clipG u v n)) atTop
      (𝓝 (u ^ α * v ^ (1 - α))) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  rcases eq_or_lt_of_le hu with h | hu'
  · subst h
    simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hv with h | hv'
  · subst h
    simp only [clipG, if_neg hu'.ne', if_true, Real.zero_rpow hα1.ne', mul_zero]
    have : Tendsto (fun n : ℕ => Real.exp ((α - 1) * n)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using this.const_mul u
  have hev : ∀ᶠ n : ℕ in atTop, u * Real.exp ((α - 1) * clipG u v n) = u ^ α * v ^ (1 - α) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      |Real.log u - Real.log v|] with n hn
    obtain ⟨h1, h2⟩ := abs_le.1 hn
    rw [clipG, if_neg hu'.ne', if_neg hv'.ne', min_eq_right h2, max_eq_right h1,
      Real.rpow_def_of_pos hu', Real.rpow_def_of_pos hv']
    conv_lhs => arg 1; rw [← Real.exp_log hu']
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  exact Tendsto.congr' (EventuallyEq.symm hev) tendsto_const_nhds

lemma clip_dom (α u v N : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hN : 0 ≤ N) :
    u * Real.exp ((α - 1) * clipG u v N) ≤ 2 := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  rcases eq_or_lt_of_le hu with h | hu'
  · subst h; simp
  have key : ∀ t : ℝ, 0 ≤ t → u * Real.exp ((α - 1) * t) ≤ 2 := by
    intro t ht
    have : Real.exp ((α - 1) * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    nlinarith [Real.exp_pos ((α - 1) * t)]
  unfold clipG
  rw [if_neg hu'.ne']
  split_ifs with h0
  · exact key N hN
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm h0)
  set L := Real.log u - Real.log v with hL
  by_cases h : 0 ≤ max (-N) (min N L)
  · exact key _ h
  · have hge : L ≤ max (-N) (min N L) := by
      have h' : min N L < 0 := lt_of_le_of_lt (le_max_right _ _) (not_le.1 h)
      have hL0 : L < 0 := by
        rcases min_lt_iff.1 h' with h2 | h2
        · linarith
        · exact h2
      exact le_max_of_le_right (le_min (hL0.le.trans hN) le_rfl)
    have h1 : u * Real.exp ((α - 1) * max (-N) (min N L)) ≤ u * Real.exp ((α - 1) * L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left hge (by linarith))) hu
    have h2 : u * Real.exp ((α - 1) * L) = u ^ α * v ^ (1 - α) := by
      rw [Real.rpow_def_of_pos hu', Real.rpow_def_of_pos hv']
      conv_lhs => arg 1; rw [← Real.exp_log hu']
      rw [hL, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h3 : u ^ α * v ^ (1 - α) ≤ 1 * 1 :=
      mul_le_mul (Real.rpow_le_one hu hu1 hα0.le) (Real.rpow_le_one hv hv1 hα1.le)
        (Real.rpow_nonneg hv _) zero_le_one
    linarith

lemma clipG_swap (u v N : ℝ) (hN : 0 ≤ N) (hv : v ≠ 0) : clipG v u N = -clipG u v N := by
  unfold clipG
  rw [if_neg hv]
  by_cases hu : u = 0
  · simp [hu]
  rw [if_neg hu, if_neg hu, if_neg hv]
  have e : Real.log v - Real.log u = -(Real.log u - Real.log v) := by ring
  rw [e]
  set L := Real.log u - Real.log v
  rcases le_total L (-N) with h1 | h1
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1,
      min_eq_left (show N ≤ -L by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total L N with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1, min_eq_right (show -L ≤ N by linarith),
      max_eq_right (show -N ≤ -L by linarith)]
  · rw [min_eq_left h2, max_eq_right (show -N ≤ N by linarith),
      min_eq_right (show -L ≤ N by linarith), max_eq_left (show -L ≤ -N by linarith)]

lemma tendsto_lint (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) *
        clipG (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal n)) ∂P) atTop
      (𝓝 (affinity α P Q)) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  set ρ := P + Q with hρ
  set p := P.rnDeriv ρ with hp
  set q := Q.rnDeriv ρ with hq
  have hpm : Measurable p := Measure.measurable_rnDeriv _ _
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  have hgm : ∀ n : ℕ, Measurable (fun x => clipG (p x).toReal (q x).toReal n) := by
    intro n
    unfold clipG
    refine Measurable.ite (hpm.ennreal_toReal (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (hqm.ennreal_toReal (measurableSet_singleton 0)) measurable_const ?_)
    exact measurable_const.max (measurable_const.min
      ((Real.measurable_log.comp hpm.ennreal_toReal).sub
        (Real.measurable_log.comp hqm.ennreal_toReal)))
  have e : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) *
        clipG (p x).toReal (q x).toReal n)) ∂P
      = ∫⁻ x, p x * ENNReal.ofReal (Real.exp ((α - 1) *
        clipG (p x).toReal (q x).toReal n)) ∂ρ := fun n =>
    lintegral_eq_rho P ρ (acP P Q) _ ((measurable_const.mul (hgm n)).exp.ennreal_ofReal)
  simp only [e]
  unfold affinity
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 2)
    (fun n => hpm.mul ((measurable_const.mul (hgm n)).exp.ennreal_ofReal)) (fun n => ?_)
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) ?_
  · filter_upwards [leP P Q, leQ P Q] with x h1 h2
    have pt : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    have u1 : (p x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
    have v1 : (q x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h2
    have := clip_dom α _ _ n hα ENNReal.toReal_nonneg u1 ENNReal.toReal_nonneg v1
      (Nat.cast_nonneg n)
    have h3 := ENNReal.ofReal_le_ofReal this
    rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal pt,
      ENNReal.ofReal_ofNat] at h3
  · filter_upwards [leP P Q, leQ P Q] with x h1 h2
    have pt : p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    have qt : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h2
    have h3 := ENNReal.tendsto_ofReal (tendsto_clip α _ _ hα
      (ENNReal.toReal_nonneg (a := p x)) (ENNReal.toReal_nonneg (a := q x)))
    have e1 : ENNReal.ofReal ((p x).toReal ^ α * (q x).toReal ^ (1 - α))
        = p x ^ α * q x ^ (1 - α) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα1.le,
        ENNReal.ofReal_toReal pt, ENNReal.ofReal_toReal qt]
    rw [e1] at h3
    refine h3.congr fun n => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal pt]

lemma affinity_swap (α : ℝ) : affinity (1 - α) Q P = affinity α P Q := by
  unfold affinity
  rw [add_comm Q P]
  refine lintegral_congr fun x => ?_
  rw [mul_comm, sub_sub_cancel]

lemma tendsto_lint' (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (Real.exp (α *
        clipG (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal n)) ∂Q) atTop
      (𝓝 (affinity α P Q)) := by
  have hα' : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h := tendsto_lint Q P (1 - α) hα'
  rw [affinity_swap, add_comm Q P] at h
  refine h.congr fun n => lintegral_congr_ae ?_
  have hQ : ∀ᵐ x ∂Q, Q.rnDeriv (P + Q) x ≠ 0 ∧ Q.rnDeriv (P + Q) x ≠ ⊤ := by
    filter_upwards [Measure.rnDeriv_pos (acQ P Q), (acQ P Q).ae_le (leQ P Q)] with x h1 h2
    exact ⟨h1.ne', ne_top_of_le_ne_top ENNReal.one_ne_top h2⟩
  filter_upwards [hQ] with x hx
  have : (Q.rnDeriv (P + Q) x).toReal ≠ 0 := (ENNReal.toReal_pos hx.1 hx.2).ne'
  rw [clipG_swap _ _ n (Nat.cast_nonneg n) this]
  congr 2; ring

end Setup

end PrivBayesTest.Dev.KL

namespace PrivBayesTest

open PrivBayesTest.Dev.KL

theorem chk_lemma_B_3 {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    -ENNReal.log (affinity α P Q) =
        ⨅ R : ProbabilityMeasure X, ((ENNReal.ofReal α * InformationTheory.klDiv (R : Measure X) P
          + ENNReal.ofReal (1 - α) * InformationTheory.klDiv (R : Measure X) Q : ENNReal) : EReal) ∧
      -ENNReal.log (affinity α P Q) =
        ⨆ (g : X → ℝ) (_ : Measurable g),
          (-((α : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g x)) ∂P)
            - ((1 - α : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (α * g x)) ∂Q)) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  constructor
  · refine le_antisymm (le_iInf fun R => neg_log_affinity_le P Q α hα (R : Measure X)) ?_
    by_cases h0 : affinity α P Q = 0
    · rw [h0, ENNReal.log_zero, EReal.neg_bot]; exact le_top
    obtain ⟨R, hR⟩ := exists_attain P Q α hα h0
    exact iInf_le_of_le R hR
  have hpos : ∀ (S : Measure X) [IsProbabilityMeasure S] (c : ℝ) (g : X → ℝ), Measurable g →
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * g x)) ∂S ≠ 0 := by
    intro S _ c g hg h
    rw [lintegral_eq_zero_iff (by fun_prop)] at h
    obtain ⟨x, hx⟩ := h.exists
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    exact absurd hx (not_le.2 (Real.exp_pos _))
  refine le_antisymm ?_ (iSup₂_le fun g hg => ?_)
  swap
  · rw [neg_log_combo α hα _ _ (hpos P _ g hg) (hpos Q _ g hg), EReal.neg_le_neg_iff]
    exact ENNReal.log_monotone (holder_le P Q α hα g hg)
  set g : ℕ → X → ℝ := fun n x =>
    clipG (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal n with hg
  have hpm : Measurable (fun x => (P.rnDeriv (P + Q) x).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hqm : Measurable (fun x => (Q.rnDeriv (P + Q) x).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    simp only [hg, clipG]
    refine Measurable.ite (hpm (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (hqm (measurableSet_singleton 0)) measurable_const ?_)
    exact measurable_const.max (measurable_const.min
      ((Real.measurable_log.comp hpm).sub (Real.measurable_log.comp hqm)))
  have h1 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g n x)) ∂P) atTop
      (𝓝 (affinity α P Q)) := tendsto_lint P Q α hα
  have h2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (Real.exp (α * g n x)) ∂Q) atTop
      (𝓝 (affinity α P Q)) := tendsto_lint' P Q α hα
  have hZt := affinity_ne_top P Q α hα
  have h3 : Tendsto (fun n => (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g n x)) ∂P) ^ α
      * (∫⁻ x, ENNReal.ofReal (Real.exp (α * g n x)) ∂Q) ^ (1 - α)) atTop
      (𝓝 (affinity α P Q ^ α * affinity α P Q ^ (1 - α))) := by
    refine ENNReal.Tendsto.mul (h1.ennrpow_const α) (Or.inr ?_) (h2.ennrpow_const (1 - α))
      (Or.inr ?_)
    · exact ENNReal.rpow_ne_top_of_nonneg hα1.le hZt
    · exact ENNReal.rpow_ne_top_of_nonneg hα0.le hZt
  have e : affinity α P Q ^ α * affinity α P Q ^ (1 - α) = affinity α P Q := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hα0.le hα1.le]
    simp
  rw [e] at h3
  have h4 : Tendsto (fun n => -ENNReal.log
      ((∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g n x)) ∂P) ^ α
        * (∫⁻ x, ENNReal.ofReal (Real.exp (α * g n x)) ∂Q) ^ (1 - α))) atTop
      (𝓝 (-ENNReal.log (affinity α P Q))) :=
    (continuous_neg.tendsto _).comp ((ENNReal.continuous_log.tendsto _).comp h3)
  refine le_of_tendsto' h4 fun n => ?_
  refine le_iSup₂_of_le (g n) (hgm n) ?_
  rw [neg_log_combo α hα _ _ (hpos P _ _ (hgm n)) (hpos Q _ _ (hgm n))]

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_lemma_B_3 := @PrivBayesTest.chk_lemma_B_3
