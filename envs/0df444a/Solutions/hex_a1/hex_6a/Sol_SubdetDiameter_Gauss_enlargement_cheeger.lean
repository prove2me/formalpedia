-- Prove2me | solution 1 for SubdetDiameter.Gauss.enlargement_cheeger
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:11.14779+00:00
-- url     : https://prove2.me/submissions/0c017900-9a22-4091-8f12-aefa0a91bef7

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_11.hex_35.Thm_RobustOpt2009_MatrixChance_borell_enlargement_B_5
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace SubdetDiameter.Gauss.Aux_enlargement_cheeger
noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1
noncomputable def G (a : ℝ) : ℝ := γ1.real (Iic a)
lemma phi_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]
lemma real_eq_integral (s : Set ℝ) : γ1.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, γ1, gaussianReal_apply_eq_integral 0 one_ne_zero s,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg_of_ae (ae_of_all _ (gaussianPDFReal_nonneg 0 1))
lemma G_add (a b : ℝ) (hab : a ≤ b) : G b = G a + γ1.real (Ioc a b) := by
  unfold G
  rw [← Iic_union_Ioc_eq_Iic hab, measureReal_union _ measurableSet_Ioc]
  exact Set.disjoint_left.2 (fun x hx hx' => by simp at hx hx'; linarith [hx'.1])
lemma Ioc_lower (a b c : ℝ) (hab : a ≤ b) (hc : ∀ x ∈ Ioc a b, x ^ 2 ≤ c) :
    (b - a) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c / 2)) ≤ γ1.real (Ioc a b) := by
  rw [real_eq_integral]
  have h1 : ∫ x in Ioc a b, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c / 2) ≤
      ∫ x in Ioc a b, gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on ?_ ((integrable_gaussianPDFReal 0 1).integrableOn)
      measurableSet_Ioc ?_
    · exact integrableOn_const (by simp)
    · intro x hx
      rw [phi_eq]
      gcongr
      linarith [hc x hx]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at h1
  exact h1
lemma Ioc_upper (a b : ℝ) (hab : a ≤ b) : γ1.real (Ioc a b) ≤ b - a := by
  rw [real_eq_integral]
  have h1 : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ x in Ioc a b, (1 : ℝ) := by
    refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn)
      (integrableOn_const (by simp)) measurableSet_Ioc ?_
    intro x _
    rw [phi_eq]
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
    have h3 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 := by
          apply mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one
      _ = 1 := by ring
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_one] at h1
  exact h1
lemma G_continuous : Continuous G := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · have e := G_add x y h
    have := Ioc_upper x y h
    have h0 : 0 ≤ γ1.real (Ioc x y) := measureReal_nonneg
    have h1 := neg_le_abs (x - y)
    rw [abs_le]; constructor <;> linarith
  · have e := G_add y x h
    have := Ioc_upper y x h
    have h0 : 0 ≤ γ1.real (Ioc y x) := measureReal_nonneg
    have h1 := le_abs_self (x - y)
    rw [abs_le]; constructor <;> linarith
lemma G_strict (a b : ℝ) (hab : a < b) : G a < G b := by
  rw [G_add a b hab.le]
  have := Ioc_lower a b (a ^ 2 + b ^ 2) hab.le (by
    intro x hx
    rcases le_total 0 x with h | h
    · nlinarith [hx.1, hx.2]
    · nlinarith [hx.1, hx.2])
  have hpos : 0 < (b - a) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2 + b ^ 2) / 2)) := by
    apply mul_pos (by linarith)
    apply mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
  linarith
lemma G_zero : G 0 = 1 / 2 := by
  have hfull := integral_gaussianPDFReal_eq_one (0 : ℝ) (v := 1) one_ne_zero
  have hc := integral_add_compl (μ := volume) (measurableSet_Iic (a := (0 : ℝ)))
    (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic] at hc
  have hsym : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x = ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 1 x := by
    rw [show (Ioi (0:ℝ)) = Ioi (-0) by simp, ← integral_comp_neg_Iic]
    congr 1; funext x; rw [phi_eq, phi_eq]; ring_nf
  unfold G; rw [real_eq_integral]
  linarith
lemma G_eq_cdf (a : ℝ) : G a = cdf γ1 a := by
  rw [cdf_eq_real]; rfl
lemma exists_t0 (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 1 / 2) : ∃ t₀ : ℝ, t₀ ≤ 0 ∧ G t₀ = p := by
  have hlim : Tendsto G atBot (𝓝 0) := by
    have := tendsto_cdf_atBot (μ := γ1)
    simpa [funext G_eq_cdf] using this
  obtain ⟨a, ha⟩ := (hlim.eventually (gt_mem_nhds hp)).exists_forall_of_atBot
  have ha' : G (min a 0) < p := ha _ (min_le_left _ _)
  have hivt := intermediate_value_Icc (min_le_right a 0) G_continuous.continuousOn
  have : p ∈ Icc (G (min a 0)) (G 0) := ⟨ha'.le, by rw [G_zero]; exact hp2⟩
  obtain ⟨t, ht, htp⟩ := hivt this
  exact ⟨t, ht.2, htp⟩
lemma G_le_mills (t₀ : ℝ) (ht : t₀ ≤ 0) : G t₀ ≤ Real.exp (-t₀ ^ 2 / 2) / 2 := by
  unfold G; rw [real_eq_integral]
  set g : ℝ → ℝ := fun y => Real.exp (-(1 / 2 : ℝ) * y ^ 2) with hg
  have hgi : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hmono : ∫ x in Iic t₀, gaussianPDFReal 0 1 x ≤
      ∫ x in Iic t₀, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t₀ ^ 2 / 2) * g (x - t₀) := by
    refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn) ?_
      measurableSet_Iic ?_
    · exact ((hgi.comp_sub_right t₀).const_mul _).integrableOn
    · intro x hx
      simp only [mem_Iic] at hx
      rw [phi_eq, hg, mul_assoc]
      gcongr
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (neg_nonneg.2 ht) (sub_nonneg.2 hx)]
  have htrans : ∫ x in Iic t₀, g (x - t₀) = ∫ y in Iic (0 : ℝ), g y := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    rw [← integral_sub_right_eq_self (μ := volume) (fun y => (Iic (0 : ℝ)).indicator g y) t₀]
    congr 1; funext x
    simp only [Set.indicator, mem_Iic, sub_nonpos]
  have hhalf : ∫ y in Iic (0 : ℝ), g y = Real.sqrt (2 * Real.pi) / 2 := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, hg]
    simp only [neg_sq]
    rw [integral_gaussian_Ioi]
    congr 2; field_simp
  rw [integral_const_mul, htrans, hhalf] at hmono
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  calc _ ≤ _ := hmono
    _ = Real.exp (-t₀ ^ 2 / 2) / 2 := by field_simp
open RobustOpt2009.MatrixChance in
lemma nt_coe (r : ℝ) : normalTail (r : EReal) = 1 - G r := by
  unfold normalTail G
  have : {x : ℝ | (r : EReal) < (x : EReal)} = (Iic r)ᶜ := by
    ext x; simp [EReal.coe_lt_coe_iff]
  rw [this, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic]
open RobustOpt2009.MatrixChance in
lemma nt_bot : normalTail (⊥ : EReal) = 1 := by
  unfold normalTail
  have : {x : ℝ | (⊥ : EReal) < (x : EReal)} = univ := by
    ext x; simp [EReal.bot_lt_coe]
  rw [this, measure_univ, ENNReal.toReal_one]
open RobustOpt2009.MatrixChance in
lemma nt_anti (s s' : EReal) (h : s ≤ s') : normalTail s' ≤ normalTail s := by
  unfold normalTail
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun x hx => lt_of_le_of_lt h hx))
open RobustOpt2009.MatrixChance in
lemma tq_ge (p t₀ : ℝ) (hp : 0 < p) (hG : G t₀ = p) : (t₀ : EReal) ≤ tailQuantile (1 - p) := by
  unfold tailQuantile
  apply le_sInf
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  induction t using EReal.rec with
  | bot => rw [nt_bot] at ht; linarith
  | coe r =>
    rw [nt_coe] at ht
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    have := G_strict r t₀ (lt_of_not_ge hlt)
    linarith
  | top => exact le_top
lemma sqrt_const : Real.sqrt (2 / Real.pi) / 2 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi := Real.pi_pos
  have h2 : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 by
      field_simp, Real.sqrt_sq (by norm_num)]
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp
  try linarith
end SubdetDiameter.Gauss.Aux_enlargement_cheeger
open SubdetDiameter.Gauss.Aux_enlargement_cheeger in
theorem solution (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsClosed X)
    (hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal)
    (hhalf : (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal +
        ε * Real.sqrt (2 / Real.pi) * (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal *
          Real.exp (-ε ^ 2 / 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n)) {x | Metric.infDist x X < ε}).toReal := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set p := (γ X).toReal with hp
  obtain ⟨t₀, ht0, hGt⟩ := exists_t0 p hpos hhalf
  have hmills := G_le_mills t₀ ht0
  have key : ∀ ε₁ : ℝ, 0 < ε₁ →
      p + ε₁ * Real.sqrt (2 / Real.pi) * p * Real.exp (-ε₁ ^ 2 / 2) ≤
        (γ {x | Metric.infDist x X ≤ ε₁}).toReal := by
    intro ε₁ hε₁
    have hb := RobustOpt2009.MatrixChance.borell_enlargement_B_5 X p ε₁ hX hpos hε₁.le le_rfl
    have h1 : RobustOpt2009.MatrixChance.normalTail
        (RobustOpt2009.MatrixChance.tailQuantile (1 - p) + (ε₁ : EReal)) ≤ 1 - G (t₀ + ε₁) := by
      rw [← nt_coe]
      apply nt_anti
      rw [EReal.coe_add]
      exact add_le_add_left (tq_ge p t₀ hpos hGt) _
    have hcompl : {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x X ≤ ε₁}ᶜ =
        {x | ε₁ < Metric.infDist x X} := by
      ext x; simp [not_le]
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x X ≤ ε₁} :=
      measurableSet_le (Metric.continuous_infDist_pt X).measurable measurable_const
    have h2 : (γ {x | Metric.infDist x X ≤ ε₁}).toReal =
        1 - (γ {x | ε₁ < Metric.infDist x X}).toReal := by
      rw [← hcompl, ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub hmeas]
      ring
    have h3 := G_add t₀ (t₀ + ε₁) (by linarith)
    have h4 := Ioc_lower t₀ (t₀ + ε₁) (t₀ ^ 2 + ε₁ ^ 2) (by linarith) (by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      nlinarith [mul_nonneg (neg_nonneg.2 ht0) (sub_nonneg.2 hx1.le)])
    rw [show t₀ + ε₁ - t₀ = ε₁ by ring, show -(t₀ ^ 2 + ε₁ ^ 2) / 2 = -t₀ ^ 2 / 2 + -ε₁ ^ 2 / 2 by
      ring, Real.exp_add] at h4
    have h5 : Real.sqrt (2 / Real.pi) * p ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t₀ ^ 2 / 2) := by
      rw [← sqrt_const]
      have hs : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
      nlinarith
    have h6 : ε₁ * Real.sqrt (2 / Real.pi) * p * Real.exp (-ε₁ ^ 2 / 2) ≤
        ε₁ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t₀ ^ 2 / 2) * Real.exp (-ε₁ ^ 2 / 2))) := by
      have he := Real.exp_pos (-ε₁ ^ 2 / 2)
      calc ε₁ * Real.sqrt (2 / Real.pi) * p * Real.exp (-ε₁ ^ 2 / 2)
          = ε₁ * Real.exp (-ε₁ ^ 2 / 2) * (Real.sqrt (2 / Real.pi) * p) := by ring
        _ ≤ ε₁ * Real.exp (-ε₁ ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t₀ ^ 2 / 2)) := by
          gcongr
        _ = _ := by ring
    linarith
  have hcont : Continuous (fun ε₁ : ℝ =>
      p + ε₁ * Real.sqrt (2 / Real.pi) * p * Real.exp (-ε₁ ^ 2 / 2)) := by fun_prop
  have htend := (hcont.tendsto ε).mono_left (nhdsWithin_le_nhds (s := Iio ε))
  apply le_of_tendsto htend
  have hev : ∀ᶠ ε₁ in 𝓝[<] ε, 0 < ε₁ := by
    filter_upwards [Ioo_mem_nhdsLT hε] with x hx using hx.1
  filter_upwards [hev, self_mem_nhdsWithin] with ε₁ h0 hlt
  refine (key ε₁ h0).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  exact lt_of_le_of_lt hx (mem_Iio.1 hlt)
