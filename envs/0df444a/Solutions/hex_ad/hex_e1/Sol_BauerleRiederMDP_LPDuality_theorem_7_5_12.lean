-- Prove2me | solution 1 for BauerleRiederMDP.LPDuality.theorem_7_5_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:51:33.632607+00:00
-- url     : https://prove2.me/submissions/440f6eee-ee76-4af3-ac21-43119140ccd7

import Mathlib
import Definitions.hex_c2.hex_e6.Def_MDPFinance_LPDuality_Model
import Definitions.hex_ba.hex_46.Def_MDPFinance_LPDuality_Bounding
import Definitions.hex_a2.hex_73.Def_MDPFinance_LPDuality_Value
import Definitions.hex_24.hex_29.Def_BauerleRiederMDP_LPDuality_bellmanOpReal
import Definitions.hex_24.hex_71.Def_BauerleRiederMDP_LPDuality_IMc
import Definitions.hex_ca.hex_36.Def_BauerleRiederMDP_LPDuality_GridScheme
import Definitions.hex_b5.hex_ef.Def_BauerleRiederMDP_LPDuality_gridBound
import Definitions.hex_b4.hex_64.Def_BauerleRiederMDP_LPDuality_gridOp
import Definitions.hex_4d.hex_c0.Def_BauerleRiederMDP_LPDuality_normG
import Definitions.hex_fd.hex_e7.Def_BauerleRiederMDP_LPDuality_alphaG

open MeasureTheory ProbabilityTheory Filter Topology MDPFinance.LPDuality BauerleRiederMDP.LPDuality
namespace G7512Aux

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

theorem coe_sup_zero (a : ℝ) : (((a:ℝ):EReal) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [sup_eq_right.2 (EReal.coe_nonpos.2 h)]; simp [ENNReal.ofReal_of_nonpos h]
  · rw [sup_eq_left.2 (EReal.coe_nonneg.2 h)]; exact EReal.real_coe_toENNReal a

theorem ereal_int (μ : Measure E) (g : E → ℝ) (hg : Integrable g μ) :
    erealIntegral μ (fun x => (g x : EReal)) = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  unfold erealIntegral
  have h1 : ∀ x, ((g x : EReal) ⊔ 0).toENNReal = ENNReal.ofReal (g x) := fun x => coe_sup_zero _
  have h2 : ∀ x, ((-(g x : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-g x) := fun x => by
    rw [← EReal.coe_neg]; exact coe_sup_zero _
  simp_rw [h1, h2]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  have f1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self (g x)))
      (by simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).1 hg.2)).ne
  have f2 : ∫⁻ x, ENNReal.ofReal (-g x) ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_abs (g x)))
      (by simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).1 hg.2)).ne
  rw [← EReal.coe_ennreal_toReal f1, ← EReal.coe_ennreal_toReal f2, ← EReal.coe_neg,
    ← EReal.coe_add, sub_eq_add_neg]

theorem ereal_mono (μ : Measure E) (u w : E → EReal) (h : ∀ x, u x ≤ w x) :
    erealIntegral μ u ≤ erealIntegral μ w := by
  unfold erealIntegral
  apply add_le_add
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun x => EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) 0))
  · exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun x => EReal.toENNReal_le_toENNReal
        (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) 0)))

theorem intQb (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (xa : E × A) (hxa : xa ∈ M.D) :
    Integrable b (M.Q xa) := by
  have hlt : ∫⁻ x', ENNReal.ofReal (b x') ∂(M.Q xa) < ⊤ :=
    lt_of_le_of_lt (hb.hQ xa hxa) ENNReal.ofReal_lt_top
  exact ⟨hb.hb_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hb.hb_nonneg _)).2 hlt⟩

theorem intQb_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (xa : E × A) (hxa : xa ∈ M.D) :
    ∫ x', b x' ∂(M.Q xa) ≤ αb * b xa.1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb.hb_nonneg)
    hb.hb_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb.hαb (hb.hb_nonneg _)) (hb.hQ xa hxa)

theorem intQ (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (hvm : Measurable v) (c : ℝ)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    Integrable v (M.Q xa) :=
  ((intQb M b cr αb hb xa hxa).const_mul c).mono' hvm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hv x)

theorem int_bound (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    |∫ x', v x' ∂(M.Q xa)| ≤ c * (αb * b xa.1) := by
  have h1 : ‖∫ x', v x' ∂(M.Q xa)‖ ≤ ∫ x', c * b x' ∂(M.Q xa) :=
    norm_integral_le_of_norm_le ((intQb M b cr αb hb xa hxa).const_mul c) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hv x)
  rw [integral_const_mul] at h1
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left (intQb_le M b cr αb hb xa hxa) hc)

theorem L_coe (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (hvm : Measurable v) (c : ℝ)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    L M (fun x => (v x : EReal)) xa = ((M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) : ℝ) : EReal) := by
  unfold L
  rw [ereal_int _ _ (intQ M b cr αb hb v hvm c hv xa hxa)]
  norm_cast

/-- one-sided contraction estimate for `T`. -/

noncomputable def jr (M : MarkovDecisionModel E A) : (ℕ → E → A) → ℕ → E → ℝ
  | _, 0 => fun _ => 0
  | π, (n + 1) => fun x => M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))

theorem jr_props (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (n : ℕ) :
    ∀ π, IsPolicyOf M π → Measurable (jr M π n) ∧
      (∀ x, |jr M π n x| ≤ cr / (1 - M.β * αb) * b x) ∧
      ∀ x, Jnpi M M.r π n x = (jr M π n x : EReal) := by
  have hq1 : 0 < 1 - M.β * αb := by linarith
  have hK : 0 ≤ cr / (1 - M.β * αb) := div_nonneg hb.hcr hq1.le
  induction n with
  | zero =>
    intro π _
    refine ⟨measurable_const, fun x => ?_, fun x => ?_⟩
    · simp only [jr, abs_zero]; exact mul_nonneg hK (hb.hb_nonneg x)
    · simp [jr, Jnpi]
  | succ n ih =>
    intro π hπ
    have hπ' : IsPolicyOf M (fun k => π (k + 1)) := fun k => hπ (k + 1)
    obtain ⟨hm, hbd, heq⟩ := ih _ hπ'
    have hφ : Measurable (fun x : E => (x, π 0 x)) := measurable_id.prodMk (hπ 0).1
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · exact (M.hr_meas.comp hφ).add (measurable_const.mul
        ((hm.stronglyMeasurable.integral_kernel).comp_measurable hφ).measurable)
    · show |M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| ≤ _
      have h1 := hb.hr _ ((hπ 0).2 x)
      have h2 := int_bound M b cr αb hb _ _ hK hbd _ ((hπ 0).2 x)
      have hβ := M.hβ0
      have hbx := hb.hb_nonneg x
      have e : cr / (1 - M.β * αb) = cr + M.β * αb * (cr / (1 - M.β * αb)) := by
        field_simp; ring
      calc _ ≤ |M.r (x, π 0 x)| + |M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| :=
            abs_add_le _ _
        _ = |M.r (x, π 0 x)| + M.β * |∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| := by
            rw [abs_mul, abs_of_pos hβ]
        _ ≤ cr * b x + M.β * (cr / (1 - M.β * αb) * (αb * b x)) := by gcongr
        _ = (cr + M.β * αb * (cr / (1 - M.β * αb))) * b x := by ring
        _ = _ := by rw [← e]
    · show (M.r (x, π 0 x) : EReal) + (M.β : EReal) *
          erealIntegral (M.Q (x, π 0 x)) (Jnpi M M.r (fun k => π (k + 1)) n) = _
      have : Jnpi M M.r (fun k => π (k + 1)) n = fun y => (jr M (fun k => π (k + 1)) n y : EReal) :=
        funext heq
      rw [this, ereal_int _ _ (intQ M b cr αb hb _ hm _ hbd _ ((hπ 0).2 x))]
      show _ = ((M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) : ℝ) : EReal)
      norm_cast

theorem jr_upper (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x)
    (hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1) (n : ℕ) :
    ∀ π, IsPolicyOf M π → ∀ x, jr M π n x ≤ v x + (M.β * αb) ^ n * c * b x := by
  induction n with
  | zero =>
    intro π _ x
    simp only [jr, pow_zero, one_mul]
    have := hv x; rw [abs_le] at this; linarith
  | succ n ih =>
    intro π hπ x
    have hπ' : IsPolicyOf M (fun k => π (k + 1)) := fun k => hπ (k + 1)
    obtain ⟨hm, hbd, -⟩ := jr_props M b cr αb hb hαb n _ hπ'
    have hxa := (hπ 0).2 x
    have hβ := M.hβ0
    show M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) ≤ _
    have hI1 := intQ M b cr αb hb _ hm _ hbd _ hxa
    have hI2 := intQ M b cr αb hb v hvm c hv _ hxa
    have hI3 := intQb M b cr αb hb _ hxa
    have hmono : ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) ≤
        ∫ x', (v x' + (M.β * αb) ^ n * c * b x') ∂(M.Q (x, π 0 x)) :=
      integral_mono hI1 (hI2.add (hI3.const_mul _)) (fun y => ih _ hπ' y)
    rw [integral_add hI2 (hI3.const_mul _), integral_const_mul] at hmono
    have hb2 := intQb_le M b cr αb hb _ hxa
    have hs := hsub _ hxa
    have hq : 0 ≤ (M.β * αb) ^ n * c := mul_nonneg (pow_nonneg (mul_nonneg hβ.le hb.hαb) _) hc
    have h3 := mul_le_mul_of_nonneg_left hb2 hq
    have h4 := mul_le_mul_of_nonneg_left hmono hβ.le
    calc _ ≤ M.r (x, π 0 x) + M.β * (∫ x', v x' ∂(M.Q (x, π 0 x)) +
          (M.β * αb) ^ n * c * ∫ x', b x' ∂(M.Q (x, π 0 x))) := by linarith
      _ ≤ v x + M.β * ((M.β * αb) ^ n * c * (αb * b x)) := by
          have := mul_le_mul_of_nonneg_left h3 hβ.le; simp only at hs; nlinarith
      _ = _ := by ring

theorem jr_stat (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x) (f : E → A) (hf : IsDecisionRuleOf M f)
    (hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x) (n : ℕ) :
    ∀ x, |jr M (fun _ => f) n x - v x| ≤ (M.β * αb) ^ n * c * b x := by
  have hpol : IsPolicyOf M (fun _ => f) := fun _ => hf
  induction n with
  | zero =>
    intro x
    simp only [jr, pow_zero, one_mul, zero_sub, abs_neg]; exact hv x
  | succ n ih =>
    intro x
    obtain ⟨hm, hbd, -⟩ := jr_props M b cr αb hb hαb n _ hpol
    have hxa := hf.2 x
    have hβ := M.hβ0
    show |M.r (x, f x) + M.β * ∫ x', jr M (fun _ => f) n x' ∂(M.Q (x, f x)) - v x| ≤ _
    have e : M.r (x, f x) + M.β * ∫ x', jr M (fun _ => f) n x' ∂(M.Q (x, f x)) - v x =
        M.β * ∫ x', (jr M (fun _ => f) n x' - v x') ∂(M.Q (x, f x)) := by
      rw [integral_sub (intQ M b cr αb hb _ hm _ hbd _ hxa) (intQ M b cr αb hb v hvm c hv _ hxa)]
      have := hfix x; linarith
    rw [e, abs_mul, abs_of_pos hβ]
    have hq : 0 ≤ (M.β * αb) ^ n * c := mul_nonneg (pow_nonneg (mul_nonneg hβ.le hb.hαb) _) hc
    have := int_bound M b cr αb hb _ _ hq ih _ hxa
    calc M.β * |∫ x', (jr M (fun _ => f) n x' - v x') ∂(M.Q (x, f x))|
        ≤ M.β * ((M.β * αb) ^ n * c * (αb * b x)) := by gcongr
      _ = _ := by ring

theorem Jinfpi_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x)
    (hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (x : E) :
    Jinfpi M M.r π x ≤ (v x : EReal) := by
  unfold Jinfpi
  have heq : ∀ n, Jnpi M M.r π n x = (jr M π n x : EReal) := fun n =>
    (jr_props M b cr αb hb hαb n π hπ).2.2 x
  simp_rw [heq]
  have hq0 : 0 ≤ M.β * αb := mul_nonneg M.hβ0.le hb.hαb
  have hlim : Tendsto (fun n => ((v x + (M.β * αb) ^ n * c * b x : ℝ) : EReal)) atTop
      (𝓝 (v x : EReal)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).mul_const c).mul_const (b x)
    have := tendsto_const_nhds (x := v x) |>.add this
    simp only [zero_mul, add_zero] at this
    exact (continuous_coe_real_ereal.tendsto _).comp this
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    EReal.coe_le_coe_iff.2 (jr_upper M b cr αb hb hαb v hvm c hc hv hsub n π hπ x))

theorem Jinfpi_stat (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x) (f : E → A) (hf : IsDecisionRuleOf M f)
    (hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x) (x : E) :
    Jinfpi M M.r (fun _ => f) x = (v x : EReal) := by
  unfold Jinfpi
  have heq : ∀ n, Jnpi M M.r (fun _ => f) n x = (jr M (fun _ => f) n x : EReal) := fun n =>
    (jr_props M b cr αb hb hαb n _ (fun _ => hf)).2.2 x
  simp_rw [heq]
  have hq0 : 0 ≤ M.β * αb := mul_nonneg M.hβ0.le hb.hαb
  have hlim : Tendsto (fun n => jr M (fun _ => f) n x) atTop (𝓝 (v x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).mul_const c).mul_const (b x)
    simp only [zero_mul] at this
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact jr_stat M b cr αb hb hαb v hvm c hc hv f hf hfix n x) this
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq


theorem Jinf_eq (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvB : v ∈ IBb b)
    (hvT : T M (fun x => (v x : EReal)) = fun x => (v x : EReal)) (f : E → A)
    (hfmax : IsMaximizerOf M (fun x => (v x : EReal)) f) :
    (∀ x, Jinf M x = (v x : EReal)) ∧
      (∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1) ∧
      (∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x) := by
  obtain ⟨hvm, c, hc, hvc⟩ := hvB
  have hf := hfmax.1
  have hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x := by
    intro x
    have := congrFun hfmax.2 x
    rw [hvT, L_coe M b cr αb hb v hvm c hvc _ (hf.2 x)] at this
    exact EReal.coe_injective this
  have hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1 := by
    intro xa hxa
    have h1 : L M (fun x => (v x : EReal)) xa ≤ T M (fun x => (v x : EReal)) xa.1 :=
      le_iSup₂ (f := fun a (_ : a ∈ M.Dx xa.1) => L M (fun x => (v x : EReal)) (xa.1, a)) xa.2 hxa
    rw [hvT, L_coe M b cr αb hb v hvm c hvc _ hxa] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hpol : IsPolicyOf M (fun _ => f) := fun _ => hf
  have hJstat : ∀ x, Jinfpi M M.r (fun _ => f) x = (v x : EReal) :=
    Jinfpi_stat M b cr αb hb hαb v hvm c hc hvc f hf hfix
  refine ⟨fun x => ?_, hsub, hfix⟩
  apply le_antisymm
  · exact iSup₂_le fun π hπ => Jinfpi_le M b cr αb hb hαb v hvm c hc hvc hsub π hπ x
  · rw [← hJstat x]
    exact le_iSup₂ (f := fun π (_ : π ∈ {π : ℕ → E → A | IsPolicyOf M π}) =>
      Jinfpi M M.r π x) (fun _ => f) hpol

section Grid
variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [MeasurableSpace B] {S : Set V}

theorem rsup_abs {ι : Sort*} [Nonempty ι] (f : ι → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
    |⨆ i, f i| ≤ C := by
  have hbdd : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (h i)⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  rw [abs_le]
  constructor
  · exact (neg_le.1 ((neg_le_abs (f i0)).trans (h i0))).trans (le_ciSup hbdd i0) |>.trans' le_rfl
  · exact ciSup_le fun i => (le_abs_self _).trans (h i)

theorem rsup_le_add {ι : Sort*} [Nonempty ι] (f g : ι → ℝ) (C D : ℝ) (hg : ∀ i, |g i| ≤ C)
    (h : ∀ i, f i ≤ g i + D) : ⨆ i, f i ≤ (⨆ i, g i) + D := by
  have hbdd : BddAbove (Set.range g) := ⟨C, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hg i)⟩
  exact ciSup_le fun i => (h i).trans (by linarith [le_ciSup hbdd i])

theorem meas_wsum (sch : GridScheme S) (F : S → ℝ) :
    Measurable (fun x => (sch.wt x).sum (fun y c => c * F y)) := by
  haveI : Countable sch.G := sch.countable.to_subtype
  have h : (fun x => (sch.wt x).sum (fun y c => c * F y)) =
      fun x => ∑' y : sch.G, sch.wt x y * F y := by
    funext x
    rw [tsum_subtype sch.G (fun y => sch.wt x y * F y), tsum_eq_sum (s := (sch.wt x).support)]
    · unfold Finsupp.sum
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Set.indicator_of_mem (sch.supp_grid x y hy)]
    · intro y hy
      have h0 : sch.wt x y = 0 := Finsupp.notMem_support_iff.1 hy
      simp [Set.indicator_apply, h0]
  rw [h]
  exact Measurable.tsum fun y => (sch.meas y).mul_const _

theorem wsum_le (sch : GridScheme S) (F H : S → ℝ) (x : S)
    (h : ∀ y ∈ (sch.wt x).support, F y ≤ H y) :
    (sch.wt x).sum (fun y c => c * F y) ≤ (sch.wt x).sum (fun y c => c * H y) := by
  unfold Finsupp.sum
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (sch.nonneg x y)

theorem wsum_abs (sch : GridScheme S) (F : S → ℝ) (x : S) :
    |(sch.wt x).sum (fun y c => c * F y)| ≤ (sch.wt x).sum (fun y c => c * |F y|) := by
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
  rw [abs_mul, abs_of_nonneg (sch.nonneg x y)]

theorem wsum_sub (sch : GridScheme S) (F H : S → ℝ) (x : S) :
    (sch.wt x).sum (fun y c => c * F y) - (sch.wt x).sum (fun y c => c * H y) =
      (sch.wt x).sum (fun y c => c * (F y - H y)) := by
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem wsum_const (sch : GridScheme S) (C : ℝ) (x : S) :
    (sch.wt x).sum (fun _ c => c * C) = C := by
  have h1 := sch.sum_one x
  unfold Finsupp.sum at h1 ⊢
  rw [← Finset.sum_mul, h1, one_mul]

theorem wsum_mul_bound (sch : GridScheme S) (b F : S → ℝ) (d : ℝ) (x : S)
    (h : ∀ y ∈ (sch.wt x).support, |F y| ≤ d * b y) :
    |(sch.wt x).sum (fun y c => c * F y)| ≤ d * gridBound sch b x := by
  refine (wsum_abs sch F x).trans ((wsum_le sch _ (fun y => d * b y) x h).trans (le_of_eq ?_))
  unfold gridBound Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem bG_ge_one (sch : GridScheme S) (b : S → ℝ) (hb1 : ∀ x, 1 ≤ b x) (x : S) :
    1 ≤ gridBound sch b x := by
  have h1 := sch.sum_one x
  unfold Finsupp.sum at h1
  unfold gridBound Finsupp.sum
  calc (1:ℝ) = ∑ y ∈ (sch.wt x).support, sch.wt x y := h1.symm
    _ ≤ _ := Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (sch.nonneg x y) (hb1 y)

theorem bG_pos (sch : GridScheme S) (b : S → ℝ) (hb1 : ∀ x, 1 ≤ b x) (x : S) :
    0 < gridBound sch b x := lt_of_lt_of_le one_pos (bG_ge_one sch b hb1 x)

theorem bG_grid (sch : GridScheme S) (b : S → ℝ) (y : S) (hy : y ∈ sch.G) :
    gridBound sch b y = b y := by
  unfold gridBound
  rw [sch.on_grid y hy, Finsupp.sum_single_index (by simp)]
  ring

theorem wsum_grid_bound (sch : GridScheme S) (b F : S → ℝ) (d : ℝ) (x : S)
    (h : ∀ y ∈ sch.G, |F y| ≤ d * b y) :
    |(sch.wt x).sum (fun y c => c * F y)| ≤ d * gridBound sch b x :=
  wsum_mul_bound sch b F d x fun y hy => h y (sch.supp_grid x y hy)

/-! normG lemmas -/

theorem normG_le (sch : GridScheme S) (b : S → ℝ) (hb1 : ∀ x, 1 ≤ b x) (u : S → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (h : ∀ x, |u x| ≤ d * gridBound sch b x) : normG sch b u ≤ ENNReal.ofReal d := by
  unfold normG
  refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (bG_pos sch b hb1 x)]; exact h x

theorem normG_bound (sch : GridScheme S) (b : S → ℝ) (hb1 : ∀ x, 1 ≤ b x) (u : S → ℝ)
    (hN : normG sch b u ≠ ⊤) (x : S) : |u x| ≤ (normG sch b u).toReal * gridBound sch b x := by
  have h : ENNReal.ofReal (|u x| / gridBound sch b x) ≤ normG sch b u :=
    le_iSup (fun x => ENNReal.ofReal (|u x| / gridBound sch b x)) x
  have := (ENNReal.ofReal_le_iff_le_toReal hN).1 h
  rwa [div_le_iff₀ (bG_pos sch b hb1 x)] at this

theorem normG_tri (sch : GridScheme S) (b : S → ℝ) (hb1 : ∀ x, 1 ≤ b x) (f h k : S → ℝ) :
    normG sch b (fun x => f x - h x) ≤
      normG sch b (fun x => f x - k x) + normG sch b (fun x => k x - h x) := by
  unfold normG
  refine iSup_le fun x => ?_
  have hp := bG_pos sch b hb1 x
  calc ENNReal.ofReal (|f x - h x| / gridBound sch b x)
      ≤ ENNReal.ofReal (|f x - k x| / gridBound sch b x + |k x - h x| / gridBound sch b x) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← add_div]
        exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) hp.le
    _ = ENNReal.ofReal (|f x - k x| / gridBound sch b x) +
          ENNReal.ofReal (|k x - h x| / gridBound sch b x) :=
        ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hp.le) (div_nonneg (abs_nonneg _) hp.le)
    _ ≤ _ := add_le_add (le_iSup (fun x => ENNReal.ofReal (|f x - k x| / gridBound sch b x)) x)
          (le_iSup (fun x => ENNReal.ofReal (|k x - h x| / gridBound sch b x)) x)

theorem normG_self (sch : GridScheme S) (b : S → ℝ) (f : S → ℝ) :
    normG sch b (fun x => f x - f x) = 0 := by
  unfold normG; simp

end Grid

section GridM
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] {S : Set V}

theorem lint_bG_le (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ)
    (hb1 : ∀ x, 1 ≤ b x) (xa : S × A) (hxa : xa ∈ M.D) :
    ∫⁻ y, ENNReal.ofReal (gridBound sch b y) ∂(M.Q xa) ≤
      alphaG M sch b * ENNReal.ofReal (gridBound sch b xa.1) := by
  have h : (∫⁻ y, ENNReal.ofReal (gridBound sch b y) ∂(M.Q xa)) /
      ENNReal.ofReal (gridBound sch b xa.1) ≤ alphaG M sch b :=
    le_iSup₂ (f := fun xa (_ : xa ∈ M.D) => (∫⁻ y, ENNReal.ofReal (gridBound sch b y) ∂(M.Q xa)) /
      ENNReal.ofReal (gridBound sch b xa.1)) xa hxa
  have hpos : ENNReal.ofReal (gridBound sch b xa.1) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (bG_pos sch b hb1 xa.1)).ne'
  exact (ENNReal.div_le_iff hpos ENNReal.ofReal_ne_top).1 h

theorem int_bG (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ)
    (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤) (xa : S × A) (hxa : xa ∈ M.D) :
    Integrable (gridBound sch b) (M.Q xa) ∧
      ∫ y, gridBound sch b y ∂(M.Q xa) ≤ (alphaG M sch b).toReal * gridBound sch b xa.1 := by
  have hm : Measurable (gridBound sch b) := meas_wsum sch b
  have h := lint_bG_le M sch b hb1 xa hxa
  have hnn : ∀ y, 0 ≤ gridBound sch b y := fun y => (bG_pos sch b hb1 y).le
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2
    (lt_of_le_of_lt h (ENNReal.mul_lt_top hαG.lt_top ENNReal.ofReal_lt_top))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg (hnn _))
    (h.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hαG]

theorem intB (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (xa : S × A) (hxa : xa ∈ M.D) :
    Integrable (fun y => b y + gridBound sch b y) (M.Q xa) ∧
      ∫ y, (b y + gridBound sch b y) ∂(M.Q xa) ≤
        (αb + (alphaG M sch b).toReal) * (b xa.1 + gridBound sch b xa.1) := by
  have h1 := intQb M b cr αb hb xa hxa
  have h2 := int_bG M sch b hb1 hαG xa hxa
  refine ⟨h1.add h2.1, ?_⟩
  rw [integral_add h1 h2.1]
  have h3 := intQb_le M b cr αb hb xa hxa
  have := hb.hb_nonneg xa.1
  have := (bG_pos sch b hb1 xa.1).le
  have := hb.hαb
  have : 0 ≤ (alphaG M sch b).toReal := ENNReal.toReal_nonneg
  nlinarith [h2.2]

theorem intv (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v : S → ℝ) (hvm : Measurable v) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * (b x + gridBound sch b x)) (xa : S × A) (hxa : xa ∈ M.D) :
    Integrable v (M.Q xa) ∧ |∫ y, v y ∂(M.Q xa)| ≤
      c * ((αb + (alphaG M sch b).toReal) * (b xa.1 + gridBound sch b xa.1)) := by
  have hB := intB M sch b cr αb hb hb1 hαG xa hxa
  refine ⟨(hB.1.const_mul c).mono' hvm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hv x), ?_⟩
  have h1 : ‖∫ y, v y ∂(M.Q xa)‖ ≤ ∫ y, c * (b y + gridBound sch b y) ∂(M.Q xa) :=
    norm_integral_le_of_norm_le (hB.1.const_mul c) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hv x)
  rw [integral_const_mul] at h1
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left hB.2 hc)

theorem nonemptyDx (M : MarkovDecisionModel S A) (y : S) : Nonempty (M.Dx y) := by
  obtain ⟨g, _, hg⟩ := M.hD_graph; exact ⟨⟨g y, hg y⟩⟩

theorem bell_abs (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v : S → ℝ) (hvm : Measurable v) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * (b x + gridBound sch b x)) (y : S) :
    |bellmanOpReal M v y| ≤ (cr + M.β * (c * (αb + (alphaG M sch b).toReal))) *
      (b y + gridBound sch b y) := by
  haveI := nonemptyDx M y
  unfold bellmanOpReal
  apply rsup_abs
  intro a
  have hxa : (y, (a : A)) ∈ M.D := a.2
  have h1 := hb.hr _ hxa
  have h2 := (intv M sch b cr αb hb hb1 hαG v hvm c hc hv _ hxa).2
  have hβ := M.hβ0
  have hbG := (bG_pos sch b hb1 y).le
  have hcr := hb.hcr
  calc |M.r (y, ↑a) + M.β * ∫ x', v x' ∂(M.Q (y, ↑a))|
      ≤ |M.r (y, ↑a)| + M.β * |∫ x', v x' ∂(M.Q (y, ↑a))| := by
        rw [← abs_of_pos hβ, ← abs_mul, abs_of_pos hβ]; exact abs_add_le _ _
    _ ≤ cr * b y + M.β * (c * ((αb + (alphaG M sch b).toReal) * (b y + gridBound sch b y))) := by
        gcongr
    _ ≤ _ := by
        have : cr * b y ≤ cr * (b y + gridBound sch b y) := by nlinarith
        nlinarith

theorem bell_contr (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v w : S → ℝ) (hvm : Measurable v) (hwm : Measurable w) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * (b x + gridBound sch b x))
    (hw : ∀ x, |w x| ≤ c * (b x + gridBound sch b x)) (d : ℝ) (hd : 0 ≤ d)
    (hvw : ∀ x, |v x - w x| ≤ d * gridBound sch b x) (y : S) :
    |bellmanOpReal M v y - bellmanOpReal M w y| ≤
      M.β * (d * ((alphaG M sch b).toReal * gridBound sch b y)) := by
  haveI := nonemptyDx M y
  have hβ := M.hβ0
  set K := (cr + M.β * (c * (αb + (alphaG M sch b).toReal))) * (b y + gridBound sch b y)
  set Dd := M.β * (d * ((alphaG M sch b).toReal * gridBound sch b y))
  have hval : ∀ a : M.Dx y, |(M.r (y, ↑a) + M.β * ∫ x', v x' ∂(M.Q (y, ↑a))) -
      (M.r (y, ↑a) + M.β * ∫ x', w x' ∂(M.Q (y, ↑a)))| ≤ Dd := by
    intro a
    have hxa : (y, (a : A)) ∈ M.D := a.2
    have hI1 := (intv M sch b cr αb hb hb1 hαG v hvm c hc hv _ hxa).1
    have hI2 := (intv M sch b cr αb hb hb1 hαG w hwm c hc hw _ hxa).1
    have hG := int_bG M sch b hb1 hαG _ hxa
    have h1 : ‖∫ x', (v x' - w x') ∂(M.Q (y, ↑a))‖ ≤ ∫ x', d * gridBound sch b x' ∂(M.Q (y, ↑a)) :=
      norm_integral_le_of_norm_le (hG.1.const_mul d) (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using hvw x)
    rw [integral_const_mul, integral_sub hI1 hI2, Real.norm_eq_abs] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hG.2 hd)
    have e : (M.r (y, ↑a) + M.β * ∫ x', v x' ∂(M.Q (y, ↑a))) -
      (M.r (y, ↑a) + M.β * ∫ x', w x' ∂(M.Q (y, ↑a))) =
        M.β * (∫ x', v x' ∂(M.Q (y, ↑a)) - ∫ x', w x' ∂(M.Q (y, ↑a))) := by ring
    rw [e, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left h2 hβ.le
  have hbd : ∀ (u : S → ℝ), Measurable u → (∀ x, |u x| ≤ c * (b x + gridBound sch b x)) →
      ∀ a : M.Dx y, |M.r (y, ↑a) + M.β * ∫ x', u x' ∂(M.Q (y, ↑a))| ≤ K := by
    intro u hum hu a
    have hxa : (y, (a : A)) ∈ M.D := a.2
    have h1 := hb.hr _ hxa
    have h2 := (intv M sch b cr αb hb hb1 hαG u hum c hc hu _ hxa).2
    have hbG := (bG_pos sch b hb1 y).le
    have hcr := hb.hcr
    calc |M.r (y, ↑a) + M.β * ∫ x', u x' ∂(M.Q (y, ↑a))|
        ≤ |M.r (y, ↑a)| + M.β * |∫ x', u x' ∂(M.Q (y, ↑a))| := by
          rw [← abs_of_pos hβ, ← abs_mul, abs_of_pos hβ]; exact abs_add_le _ _
      _ ≤ cr * b y + M.β * (c * ((αb + (alphaG M sch b).toReal) * (b y + gridBound sch b y))) := by
          gcongr
      _ ≤ _ := by
          have : cr * b y ≤ cr * (b y + gridBound sch b y) := by nlinarith
          simp only [K]; nlinarith
  unfold bellmanOpReal
  set fv : M.Dx y → ℝ := fun a => M.r (y, ↑a) + M.β * ∫ x', v x' ∂(M.Q (y, ↑a)) with hfv
  set fw : M.Dx y → ℝ := fun a => M.r (y, ↑a) + M.β * ∫ x', w x' ∂(M.Q (y, ↑a)) with hfw
  show |(⨆ a, fv a) - ⨆ a, fw a| ≤ Dd
  rw [abs_le]
  constructor
  · have := rsup_le_add fw fv K Dd (hbd v hvm hv) (fun a => by
      have := hval a; rw [abs_le] at this; simp only [hfv, hfw]; linarith)
    linarith
  · have := rsup_le_add fv fw K Dd (hbd w hwm hw) (fun a => by
      have := hval a; rw [abs_le] at this; simp only [hfv, hfw]; linarith)
    linarith

theorem TG_bound (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v : S → ℝ) (hvm : Measurable v) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * (b x + gridBound sch b x)) (x : S) :
    |gridOp M sch v x| ≤ (2 * (cr + M.β * (c * (αb + (alphaG M sch b).toReal)))) *
      gridBound sch b x := by
  unfold gridOp
  apply wsum_grid_bound
  intro y hy
  have := bell_abs M sch b cr αb hb hb1 hαG v hvm c hc hv y
  rw [bG_grid sch b y hy] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem TG_contr (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v w : S → ℝ) (hvm : Measurable v) (hwm : Measurable w) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * (b x + gridBound sch b x))
    (hw : ∀ x, |w x| ≤ c * (b x + gridBound sch b x)) (d : ℝ) (hd : 0 ≤ d)
    (hvw : ∀ x, |v x - w x| ≤ d * gridBound sch b x) (x : S) :
    |gridOp M sch v x - gridOp M sch w x| ≤
      (M.β * d * (alphaG M sch b).toReal) * gridBound sch b x := by
  unfold gridOp
  rw [wsum_sub]
  apply wsum_grid_bound
  intro y hy
  have := bell_contr M sch b cr αb hb hb1 hαG v w hvm hwm c hc hv hw d hd hvw y
  rw [bG_grid sch b y hy] at this
  calc _ ≤ _ := this
    _ = _ := by ring

def Adm (sch : GridScheme S) (b : S → ℝ) (v : S → ℝ) : Prop :=
  Measurable v ∧ ∃ c, 0 ≤ c ∧ ∀ x, |v x| ≤ c * (b x + gridBound sch b x)

theorem TG_adm (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (v : S → ℝ) (hv : Adm sch b v) : Adm sch b (gridOp M sch v) := by
  obtain ⟨hvm, c, hc, hvc⟩ := hv
  refine ⟨meas_wsum sch (bellmanOpReal M v), 2 * (cr + M.β * (c * (αb + (alphaG M sch b).toReal))),
    ?_, fun x => ?_⟩
  · have := hb.hcr; have := M.hβ0; have := hb.hαb
    have : 0 ≤ (alphaG M sch b).toReal := ENNReal.toReal_nonneg
    positivity
  · have h := TG_bound M sch b cr αb hb hb1 hαG v hvm c hc hvc x
    have hK : 0 ≤ 2 * (cr + M.β * (c * (αb + (alphaG M sch b).toReal))) := by
      have := hb.hcr; have := M.hβ0; have := hb.hαb
      have : 0 ≤ (alphaG M sch b).toReal := ENNReal.toReal_nonneg
      positivity
    have := hb.hb_nonneg x
    nlinarith

theorem TG_contrN (M : MarkovDecisionModel S A) (sch : GridScheme S) (b : S → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαG : alphaG M sch b ≠ ⊤)
    (hγ0 : ENNReal.ofReal M.β * alphaG M sch b ≠ 0)
    (v w : S → ℝ) (hv : Adm sch b v) (hw : Adm sch b w) :
    normG sch b (fun x => gridOp M sch v x - gridOp M sch w x) ≤
      (ENNReal.ofReal M.β * alphaG M sch b) * normG sch b (fun x => v x - w x) := by
  by_cases hN : normG sch b (fun x => v x - w x) = ⊤
  · rw [hN, ENNReal.mul_top hγ0]; exact le_top
  obtain ⟨hvm, c1, hc1, hv1⟩ := hv
  obtain ⟨hwm, c2, hc2, hw2⟩ := hw
  have hB : ∀ x, 0 ≤ b x + gridBound sch b x := fun x =>
    add_nonneg (hb.hb_nonneg x) (bG_pos sch b hb1 x).le
  have hv' : ∀ x, |v x| ≤ (c1 + c2) * (b x + gridBound sch b x) := fun x => by
    nlinarith [hv1 x, hB x]
  have hw' : ∀ x, |w x| ≤ (c1 + c2) * (b x + gridBound sch b x) := fun x => by
    nlinarith [hw2 x, hB x]
  set d := (normG sch b (fun x => v x - w x)).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hβ := M.hβ0
  have h := normG_le sch b hb1 _ (M.β * d * (alphaG M sch b).toReal)
    (by have : 0 ≤ (alphaG M sch b).toReal := ENNReal.toReal_nonneg; positivity)
    (TG_contr M sch b cr αb hb hb1 hαG v w hvm hwm (c1 + c2) (by positivity) hv' hw' d hd
      (normG_bound sch b hb1 _ hN))
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_toReal hN,
    ENNReal.ofReal_toReal hαG]
  ring

end GridM

theorem abs_err (γ δ ε : ENNReal) (hγ : γ < 1) (e : ℕ → ENNReal) (he0 : e 0 ≠ ⊤)
    (hstep : ∀ m, e (m + 1) ≤ ε + γ * e m) (D : ℕ → ℕ → ENNReal)
    (htri : ∀ n j, e n ≤ e (n + j) + D n j)
    (hD : ∀ n j, D n j ≤ γ ^ n * δ * ∑ i ∈ Finset.range j, γ ^ i) (n : ℕ) :
    e n ≤ (1 - γ)⁻¹ * (γ ^ n * δ + ε) := by
  have hgeo : ∀ m, ∑ j ∈ Finset.range m, γ ^ j ≤ (1 - γ)⁻¹ := fun m =>
    (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_geometric γ).le
  have hem : ∀ m, e m ≤ γ ^ m * e 0 + ε * ∑ j ∈ Finset.range m, γ ^ j := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine (hstep m).trans ?_
      calc ε + γ * e m ≤ ε + γ * (γ ^ m * e 0 + ε * ∑ j ∈ Finset.range m, γ ^ j) := by
            gcongr
        _ = γ ^ (m + 1) * e 0 + ε * ∑ j ∈ Finset.range (m + 1), γ ^ j := by
            rw [Finset.sum_range_succ', show ∑ j ∈ Finset.range m, γ ^ (j + 1) =
              γ * ∑ j ∈ Finset.range m, γ ^ j by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_succ' γ j]
            ring
  have hfin : ∀ j, e n ≤ γ ^ (j + n) * e 0 + ((1 - γ)⁻¹ * (γ ^ n * δ + ε)) := by
    intro j
    calc e n ≤ e (n + j) + D n j := htri n j
      _ ≤ (γ ^ (n + j) * e 0 + ε * (1 - γ)⁻¹) + γ ^ n * δ * (1 - γ)⁻¹ := by
          gcongr
          · refine (hem (n + j)).trans (add_le_add le_rfl ?_)
            gcongr; exact hgeo _
          · refine (hD n j).trans ?_
            gcongr; exact hgeo _
      _ = _ := by rw [add_comm j n]; ring
  have hlim : Tendsto (fun j => γ ^ (j + n) * e 0 + ((1 - γ)⁻¹ * (γ ^ n * δ + ε))) atTop
      (𝓝 (0 * e 0 + ((1 - γ)⁻¹ * (γ ^ n * δ + ε)))) := by
    refine Tendsto.add_const _ (ENNReal.Tendsto.mul_const ?_ (Or.inr he0))
    exact (tendsto_add_atTop_iff_nat n).2 (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hγ)
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto' hlim hfin

end G7512Aux

open G7512Aux in
theorem solution {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [MeasurableSpace A] {S : Set V}
    (M : MarkovDecisionModel S A) (b : S → ℝ) (cr αb : ℝ) (hb : IsBoundingFunction M b cr αb)
    (hαb : M.β * αb < 1) (hb1 : ∀ x, 1 ≤ b x) (hbuc : UniformContinuous b)
    (hSA_T : ∀ v ∈ IMc b, ∃ w ∈ IMc b, T M (fun x => (v x : EReal)) = fun x => (w x : EReal))
    (hSA_max : ∀ v ∈ IMc b, ∃ f : S → A, IsMaximizerOf M (fun x => (v x : EReal)) f)
    (hSA_J : ∃ w ∈ IMc b, (∀ x, Jlim M x = (w x : EReal)) ∧
      T M (fun x => (w x : EReal)) = fun x => (w x : EReal)) :
    ∃ J : S → ℝ, (∀ x, Jinf M x = (J x : EReal)) ∧
      (∀ (sch : GridScheme S) (g : S → ℝ), g ∈ IMc b →
        ENNReal.ofReal M.β * alphaG M sch b < 1 → ∀ n : ℕ,
          normG sch b (fun x => J x - (gridOp M sch)^[n] g x) ≤
            (1 - ENNReal.ofReal M.β * alphaG M sch b)⁻¹ *
              ((ENNReal.ofReal M.β * alphaG M sch b) ^ n *
                  normG sch b (fun x => gridOp M sch g x - g x) +
                normG sch b (fun x => J x - gridOp M sch J x))) ∧
      (∀ {ι : Type} (l : Filter ι) (sch : ι → GridScheme S),
        Tendsto (fun i => (sch i).h) l (𝓝 0) →
          Tendsto (fun i => normG (sch i) b (fun x => J x - gridOp M (sch i) J x)) l (𝓝 0)) := by
  obtain ⟨J, hJc, -, hJT⟩ := hSA_J
  obtain ⟨f, hfmax⟩ := hSA_max J hJc
  obtain ⟨hJinf, hsub, hfix⟩ := Jinf_eq M b cr αb hb hαb J hJc.1 hJT f hfmax
  have hTJ : ∀ y, bellmanOpReal M J y = J y := by
    intro y
    haveI := nonemptyDx M y
    unfold bellmanOpReal
    have hbdd : BddAbove (Set.range fun a : M.Dx y =>
        M.r (y, (a : A)) + M.β * ∫ x', J x' ∂(M.Q (y, (a : A)))) :=
      ⟨J y, by rintro _ ⟨a, rfl⟩; exact hsub (y, (a : A)) a.2⟩
    exact le_antisymm (ciSup_le fun a => hsub (y, (a : A)) a.2)
      (le_ciSup_of_le hbdd ⟨f y, hfmax.1.2 y⟩ (hfix y).ge)
  refine ⟨J, hJinf, ?_, ?_⟩
  · intro sch g hg hγ n
    set γ := ENNReal.ofReal M.β * alphaG M sch b with hγdef
    have hβpos : 0 < ENNReal.ofReal M.β := ENNReal.ofReal_pos.2 M.hβ0
    have hαG : alphaG M sch b ≠ ⊤ := by
      intro h; rw [hγdef, h, ENNReal.mul_top hβpos.ne'] at hγ; exact absurd hγ (by simp)
    rcases isEmpty_or_nonempty S with hS | hS
    · have h0 : ∀ u, normG sch b u = 0 := fun u => by unfold normG; simp
      rw [h0]; exact zero_le
    have hγ0 : γ ≠ 0 := by
      obtain ⟨x0⟩ := hS
      obtain ⟨g0, _, hg0⟩ := M.hD_graph
      have hl := lint_bG_le M sch b hb1 _ (hg0 x0)
      haveI := M.isMarkovQ
      have h1 : 1 ≤ ∫⁻ y, ENNReal.ofReal (gridBound sch b y) ∂(M.Q (x0, g0 x0)) := by
        calc (1 : ENNReal) = ∫⁻ _, 1 ∂(M.Q (x0, g0 x0)) := by simp
          _ ≤ _ := lintegral_mono fun y => by
              simpa using ENNReal.ofReal_le_ofReal (bG_ge_one sch b hb1 y)
      have : alphaG M sch b ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hl; exact absurd (h1.trans hl) (by simp)
      exact mul_ne_zero hβpos.ne' this
    have hB : ∀ x, 0 ≤ b x + gridBound sch b x := fun x =>
      add_nonneg (hb.hb_nonneg x) (bG_pos sch b hb1 x).le
    have ofIBb : ∀ v ∈ IBb b, Adm sch b v := by
      rintro v ⟨hvm, c, hc, hvc⟩
      refine ⟨hvm, c, hc, fun x => (hvc x).trans ?_⟩
      have := (bG_pos sch b hb1 x).le
      nlinarith
    have hgA := ofIBb g hg.1
    have hJA := ofIBb J hJc.1
    obtain ⟨u, hu0, husucc, hun⟩ : ∃ u : ℕ → S → ℝ, u 0 = g ∧
        (∀ m, u (m + 1) = gridOp M sch (u m)) ∧ ∀ m, u m = (gridOp M sch)^[m] g :=
      ⟨fun m => (gridOp M sch)^[m] g, rfl, fun m => Function.iterate_succ_apply' _ _ _,
        fun m => rfl⟩
    have huA : ∀ m, Adm sch b (u m) := by
      intro m; induction m with
      | zero => rw [hu0]; exact hgA
      | succ m ih => rw [husucc]; exact TG_adm M sch b cr αb hb hb1 hαG _ ih
    set δ := normG sch b (fun x => gridOp M sch g x - g x) with hδdef
    set ε := normG sch b (fun x => J x - gridOp M sch J x) with hεdef
    by_cases htop : δ = ⊤ ∨ ε = ⊤
    · have : (1 - γ)⁻¹ * (γ ^ n * δ + ε) = ⊤ := by
        rw [ENNReal.mul_eq_top]; left
        refine ⟨ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top), ?_⟩
        rcases htop with h | h
        · rw [h, ENNReal.mul_top (pow_ne_zero _ hγ0), top_add]
        · rw [h, add_top]
      rw [this]; exact le_top
    push Not at htop
    obtain ⟨hδ, hε⟩ := htop
    have he0 : normG sch b (fun x => J x - u 0 x) ≠ ⊤ := by
      rw [hu0]
      obtain ⟨hJm, c1, hc1, hJ1⟩ := hJA
      obtain ⟨hgm, c2, hc2, hg2⟩ := hgA
      have t1 := TG_bound M sch b cr αb hb hb1 hαG J hJm c1 hc1 hJ1
      have t2 := TG_bound M sch b cr αb hb hb1 hαG g hgm c2 hc2 hg2
      have b1 := normG_bound sch b hb1 _ hε
      have b2 := normG_bound sch b hb1 _ hδ
      set K1 := 2 * (cr + M.β * (c1 * (αb + (alphaG M sch b).toReal)))
      set K2 := 2 * (cr + M.β * (c2 * (αb + (alphaG M sch b).toReal)))
      have hα0 : 0 ≤ (alphaG M sch b).toReal := ENNReal.toReal_nonneg
      have hK1 : 0 ≤ K1 := by have := hb.hcr; have := M.hβ0; have := hb.hαb; positivity
      have hK2 : 0 ≤ K2 := by have := hb.hcr; have := M.hβ0; have := hb.hαb; positivity
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (normG_le sch b hb1 _
        (ε.toReal + K1 + K2 + δ.toReal) (by positivity) fun x => ?_)
      have a1 := b1 x; have a2 := b2 x; have a3 := t1 x; have a4 := t2 x
      have : |J x - g x| ≤ |J x - gridOp M sch J x| + |gridOp M sch J x| +
          |gridOp M sch g x| + |gridOp M sch g x - g x| := by
        have := abs_sub_le (J x) (gridOp M sch J x) (g x)
        have := abs_sub_le (gridOp M sch J x) (gridOp M sch g x) (g x)
        have := abs_sub (gridOp M sch J x) (gridOp M sch g x)
        linarith
      nlinarith
    have hstep : ∀ m, normG sch b (fun x => J x - u (m + 1) x) ≤
        ε + γ * normG sch b (fun x => J x - u m x) := by
      intro m
      rw [husucc]
      exact (normG_tri sch b hb1 J (gridOp M sch (u m)) (gridOp M sch J)).trans
        (add_le_add le_rfl (TG_contrN M sch b cr αb hb hb1 hαG hγ0 J (u m) hJA (huA m)))
    have hd : ∀ k, normG sch b (fun x => u (k + 1) x - u k x) ≤ γ ^ k * δ := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, one_mul, husucc 0, hu0, hδdef]
      | succ k ih =>
        have h1 := TG_contrN M sch b cr αb hb hb1 hαG hγ0 _ _ (huA (k + 1)) (huA k)
        rw [← husucc (k + 1), ← husucc k, ← hγdef] at h1
        exact h1.trans (le_trans (mul_le_mul' le_rfl ih) (le_of_eq (by ring)))
    have hmn : ∀ m j, normG sch b (fun x => u (m + j) x - u m x) ≤
        γ ^ m * δ * ∑ i ∈ Finset.range j, γ ^ i := by
      intro m j; induction j with
      | zero => simp only [add_zero, normG_self]; exact zero_le
      | succ j ih =>
        refine (normG_tri sch b hb1 (u (m + (j + 1))) (u m) (u (m + j))).trans ?_
        rw [Finset.sum_range_succ, mul_add, add_comm]
        refine add_le_add ih ?_
        have := hd (m + j)
        rw [show m + j + 1 = m + (j + 1) by ring, pow_add] at this
        calc _ ≤ γ ^ m * γ ^ j * δ := this
          _ = _ := by ring
    have := abs_err γ δ ε hγ (fun m => normG sch b (fun x => J x - u m x)) he0 hstep
      (fun n j => normG sch b (fun x => u (n + j) x - u n x))
      (fun n j => normG_tri sch b hb1 J (u n) (u (n + j))) hmn n
    rw [hun n] at this
    exact this
  · intro ι l sch hh
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr1
    obtain ⟨η, hη, hJη⟩ := Metric.uniformContinuous_iff.1 hJc.2 r hrpos
    have hev : ∀ᶠ i in l, (sch i).h < η := hh.eventually (gt_mem_nhds hη)
    filter_upwards [hev] with i hi
    refine le_trans ?_ hr2.le
    refine normG_le (sch i) b hb1 _ r hr0 fun x => ?_
    have e1 : gridOp M (sch i) J x = ((sch i).wt x).sum (fun y c => c * J y) := by
      unfold gridOp; simp only [hTJ]
    rw [e1]
    conv_lhs => rw [← wsum_const (sch i) (J x) x]
    rw [wsum_sub]
    refine (wsum_mul_bound (sch i) (fun _ => 1) _ r x fun y hy => ?_).trans ?_
    · have := hJη (lt_of_le_of_lt ((sch i).mesh x y hy) hi)
      rw [Real.dist_eq] at this; simp only [mul_one]; exact this.le
    · have h1 : gridBound (sch i) (fun _ => (1:ℝ)) x = 1 := by
        unfold gridBound; simpa using (sch i).sum_one x
      rw [h1, mul_one]
      exact le_mul_of_one_le_right hr0 (bG_ge_one (sch i) b hb1 x)
