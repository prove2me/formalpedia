-- Prove2me | solution 1 for BOLDSelect.Balance.balanceSum_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:55:17.661712+00:00
-- url     : https://prove2.me/submissions/7aa8fc61-48bc-42ce-8884-f779e203b39d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- clamped success probability -/
noncomputable def berC (θ : ℝ) : ℝ := max 0 (min 1 θ)

lemma berC_mem (θ : ℝ) : 0 ≤ berC θ ∧ berC θ ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ber_Z_pos (c l : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) : 0 < 1 - c + c * Real.exp l := by
  rcases lt_or_eq_of_le hc.2 with h | h
  · have := Real.exp_pos l; nlinarith
  · subst h; simp [Real.exp_pos]

lemma ber_logMGF (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (l : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF
      (ENNReal.ofReal (1 - c) • Measure.dirac (0 : ℝ) + ENNReal.ofReal c • Measure.dirac (1 : ℝ)) id l
      = ((Real.log (1 - c + c * Real.exp l) : ℝ) : EReal) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
  simp only [id, mul_zero, Real.exp_zero, mul_one, ENNReal.ofReal_one, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hc.1, ← ENNReal.ofReal_add (by linarith [hc.2]) (by
    have := Real.exp_pos l; nlinarith [hc.1])]
  rw [ENNReal.log_ofReal_of_pos (ber_Z_pos c l hc)]

lemma ber_rateI {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ) :
    rateI Fam x u θ = ⨆ l : ℝ, ((l * u - Real.log (1 - berC θ + berC θ * Real.exp l) : ℝ) : EReal) := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  congr 1; funext l
  rw [hFam, ber_logMGF _ (berC_mem θ), ← EReal.coe_sub]

lemma ber_top_of_lt (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (u : ℝ) (hu : u < 0) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  -- take l negative and large
  set l := (|y| + 1) / u with hl
  have hlneg : l < 0 := div_neg_of_pos_of_neg (by positivity) hu
  refine lt_of_lt_of_le ?_ (le_iSup _ l)
  refine EReal.coe_lt_coe_iff.mpr ?_
  have hZ : 1 - c + c * Real.exp l ≤ 1 := by
    have := (Real.exp_lt_one_iff.mpr hlneg).le
    nlinarith [hc.1]
  have hlog : Real.log (1 - c + c * Real.exp l) ≤ 0 :=
    Real.log_nonpos (ber_Z_pos c l hc).le hZ
  have : l * u = |y| + 1 := by rw [hl, div_mul_cancel₀ _ hu.ne]
  have := le_abs_self y
  linarith

lemma ber_top_of_gt (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (u : ℝ) (hu : 1 < u) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set l := (|y| + 1) / (u - 1) with hl
  have hlpos : 0 < l := div_pos (by positivity) (by linarith)
  refine lt_of_lt_of_le ?_ (le_iSup _ l)
  refine EReal.coe_lt_coe_iff.mpr ?_
  have hZ : 1 - c + c * Real.exp l ≤ Real.exp l := by
    have := Real.one_lt_exp_iff.2 hlpos |>.le
    nlinarith [hc.1, hc.2]
  have hlog : Real.log (1 - c + c * Real.exp l) ≤ l := by
    have := Real.log_le_log (ber_Z_pos c l hc) hZ
    rwa [Real.log_exp] at this
  have : l * (u - 1) = |y| + 1 := by rw [hl, div_mul_cancel₀ _ (by linarith : u - 1 ≠ 0)]
  have := le_abs_self y
  nlinarith

lemma ber_top_c0 (u : ℝ) (hu : 0 < u) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - 0 + 0 * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / u))
  refine EReal.coe_lt_coe_iff.mpr ?_
  simp only [sub_zero, zero_mul, add_zero, Real.log_one]
  rw [div_mul_cancel₀ _ hu.ne']
  have := le_abs_self y; linarith

lemma ber_top_c1 (u : ℝ) (hu : u < 1) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - 1 + 1 * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ (-(|y| + 1) / (1 - u)))
  refine EReal.coe_lt_coe_iff.mpr ?_
  simp only [sub_self, one_mul, zero_add, Real.log_exp]
  have h1 : 0 < 1 - u := by linarith
  have : -(|y| + 1) / (1 - u) * u - -(|y| + 1) / (1 - u) = |y| + 1 := by field_simp; ring
  rw [this]
  have := le_abs_self y; linarith

/-- the effective domain of the clamped Bernoulli family is inside `(0,1) × (0,1)` -/
lemma ber_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (h : (u, θ) ∈ effDom Fam x) : (0 < u ∧ u < 1) ∧ (0 < θ ∧ θ < 1) := by
  unfold effDom at h
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  obtain ⟨ε, hε, hb⟩ := h
  have fin : ∀ u', |u' - u| < ε → rateI Fam x u' θ ≠ ⊤ := by
    intro u' hu'
    have : (u', θ) ∈ Metric.ball (u, θ) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt hu' hε
    exact hb this
  have hu0 : 0 < u := by
    by_contra h0; push Not at h0
    apply fin (u - ε / 2) (by rw [show u - ε / 2 - u = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]; linarith)
    rw [ber_rateI Fam hFam]; exact ber_top_of_lt _ (berC_mem θ) _ (by linarith)
  have hu1 : u < 1 := by
    by_contra h1; push Not at h1
    apply fin (u + ε / 2) (by rw [show u + ε / 2 - u = ε / 2 by ring,
      abs_of_pos (by positivity)]; linarith)
    rw [ber_rateI Fam hFam]; exact ber_top_of_gt _ (berC_mem θ) _ (by linarith)
  have fu := fin u (by simp [hε])
  rw [ber_rateI Fam hFam] at fu
  refine ⟨⟨hu0, hu1⟩, ?_, ?_⟩
  · by_contra h0; push Not at h0
    have : berC θ = 0 := by unfold berC; rw [min_eq_right (by linarith)]; exact max_eq_left h0
    rw [this] at fu; exact fu (ber_top_c0 u hu0)
  · by_contra h1; push Not at h1
    have : berC θ = 1 := by unfold berC; rw [min_eq_left h1]; exact max_eq_right zero_le_one
    rw [this] at fu; exact fu (ber_top_c1 u hu1)

/-- binary relative entropy -/
noncomputable def berK (u c : ℝ) : ℝ :=
  u * (Real.log u - Real.log c) + (1 - u) * (Real.log (1 - u) - Real.log (1 - c))

lemma ber_sup_eq (c u : ℝ) (hc : 0 < c ∧ c < 1) (hu : 0 < u ∧ u < 1) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal)) = ((berK u c : ℝ) : EReal) := by
  have hc' : 0 ≤ c ∧ c ≤ 1 := ⟨hc.1.le, hc.2.le⟩
  have hc0 : 0 < c := hc.1
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  apply le_antisymm
  · refine iSup_le fun l => EReal.coe_le_coe_iff.mpr ?_
    set Z := 1 - c + c * Real.exp l with hZdef
    have hZ : 0 < Z := ber_Z_pos c l hc'
    have he := Real.exp_pos l
    set A := c * Real.exp l / Z with hA
    set B := (1 - c) / Z with hB
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < B := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < A / u by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < B / (1 - u) by positivity)
    have lA : Real.log A = Real.log c + l - Real.log Z := by
      rw [hA, Real.log_div (by positivity) hZ.ne', Real.log_mul hc0.ne' he.ne', Real.log_exp]
    have lB : Real.log B = Real.log (1 - c) - Real.log Z := by
      rw [hB, Real.log_div hc1.ne' hZ.ne']
    rw [Real.log_div hA0.ne' hu0.ne', lA] at h1
    rw [Real.log_div hB0.ne' hu1.ne', lB] at h2
    have k1 := mul_le_mul_of_nonneg_left h1 hu0.le
    have k2 := mul_le_mul_of_nonneg_left h2 hu1.le
    have e1 : u * (A / u - 1) = A - u := by field_simp
    have e2 : (1 - u) * (B / (1 - u) - 1) = B - (1 - u) := by field_simp
    have e3 : A + B = 1 := by
      rw [hA, hB, ← add_div, div_eq_one_iff_eq hZ.ne', hZdef]; ring
    unfold berK
    nlinarith [e1, e2, e3]
  · set l := Real.log (u * (1 - c) / (c * (1 - u))) with hl
    have hq : 0 < u * (1 - c) / (c * (1 - u)) := by positivity
    refine le_of_eq_of_le ?_ (le_iSup _ l)
    refine congrArg _ ?_
    have hel : Real.exp l = u * (1 - c) / (c * (1 - u)) := Real.exp_log hq
    have hZ : 1 - c + c * Real.exp l = (1 - c) / (1 - u) := by
      rw [hel]; field_simp; ring
    have hlv : l = Real.log u + Real.log (1 - c) - Real.log c - Real.log (1 - u) := by
      rw [hl, Real.log_div (by positivity) (by positivity), Real.log_mul hu0.ne' hc1.ne',
        Real.log_mul hc0.ne' hu1.ne']; ring
    rw [hZ, Real.log_div hc1.ne' hu1.ne', hlv]
    unfold berK
    ring

lemma ber_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateD Fam x u θ = (Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ)) := by
  have hcθ : berC θ = θ := by
    unfold berC; rw [min_eq_right hθ.2.le]; exact max_eq_right hθ.1.le
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u] fun v => berK v θ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [ber_rateI Fam hFam, hcθ, ber_sup_eq θ v hθ hv, EReal.toReal_coe]
  unfold rateD
  rw [hloc.deriv_eq]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hd : HasDerivAt (fun v => berK v θ)
      ((1 * (Real.log u - Real.log θ) + u * u⁻¹) +
        ((-1) * (Real.log (1 - u) - Real.log (1 - θ)) + (1 - u) * ((-1) / (1 - u)))) u := by
    unfold berK
    have a1 : HasDerivAt (fun v => Real.log v - Real.log θ) (u⁻¹) u :=
      (Real.hasDerivAt_log hu.1.ne').sub_const _
    have a2 : HasDerivAt (fun v => Real.log (1 - v) - Real.log (1 - θ)) ((-1) / (1 - u)) u := by
      have := ((hasDerivAt_id' u).const_sub 1).log hu1.ne'
      simpa [div_eq_mul_inv] using this.sub_const (Real.log (1 - θ))
    have b1 := (hasDerivAt_id' u).mul a1
    have b2 := ((hasDerivAt_id' u).const_sub 1).mul a2
    exact b1.add b2
  rw [hd.deriv]
  have q1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.1.ne'
  have q2 : (1 - u) * ((-1) / (1 - u)) = -1 := by field_simp
  rw [q1, q2]
  ring

end BOLDSelect.Balance

open ProbabilityTheory
open scoped NNReal

namespace BOLDSelect.Balance


noncomputable def berMeas (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - c) • Measure.dirac (0 : ℝ) + ENNReal.ofReal c • Measure.dirac (1 : ℝ)

lemma berMeas_prob (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) : IsProbabilityMeasure (berMeas c) := by
  constructor
  simp only [berMeas, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hc.2]) hc.1]
  simp

lemma berMeas_integral (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂(berMeas c) = (1 - c) * f 0 + c * f 1 := by
  have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable f (r • Measure.dirac a) := fun a r hr =>
    (integrable_dirac (by simp)).smul_measure hr
  unfold berMeas
  rw [integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal (by linarith [hc.2]), ENNReal.toReal_ofReal hc.1]
  simp [smul_eq_mul]

/-- Hoeffding's lemma for a Bernoulli variable -/
lemma ber_hoeffding (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (γ : ℝ) :
    Real.log (1 - c + c * Real.exp γ) ≤ c * γ + γ ^ 2 / 8 := by
  have := berMeas_prob c hc
  have hae : ∀ᵐ ω ∂(berMeas c), (id ω : ℝ) ∈ Icc (0 : ℝ) 1 := by
    unfold berMeas
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc (a := (0:ℝ)) (b := 1))).2
        (by simp)) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc (a := (0:ℝ)) (b := 1))).2
        (by simp)) _
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := berMeas c) (X := id) aemeasurable_id hae).mgf_le γ
  have hm : (berMeas c)[id] = c := by
    rw [berMeas_integral c hc]; simp
  rw [hm] at h
  unfold mgf at h
  rw [berMeas_integral c hc] at h
  have hn : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1/4 : ℝ≥0) := by
    rw [sub_zero, nnnorm_one]; norm_num
  rw [hn] at h
  simp only [id] at h
  have e1 : γ * (0 - c) = -(c * γ) := by ring
  have e2 : γ * (1 - c) = γ + -(c * γ) := by ring
  have e3 : ((1/4 : ℝ≥0) : ℝ) * γ ^ 2 / 2 = γ ^ 2 / 8 := by push_cast; ring
  rw [e1, e2, e3, Real.exp_add] at h
  have hpos : 0 < 1 - c + c * Real.exp γ := by
    rcases eq_or_lt_of_le hc.1 with h0 | h0
    · rw [← h0]; norm_num
    · have := Real.exp_pos γ
      nlinarith [mul_pos h0 this, hc.2]
  rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
  have hE := Real.exp_pos (c * γ)
  have hinv : Real.exp (-(c * γ)) * Real.exp (c * γ) = 1 := by
    rw [← Real.exp_add]; simp
  have : (1 - c + c * Real.exp γ) * Real.exp (-(c * γ)) ≤ Real.exp (γ ^ 2 / 8) := by
    nlinarith [h]
  calc 1 - c + c * Real.exp γ
      = (1 - c + c * Real.exp γ) * Real.exp (-(c * γ)) * Real.exp (c * γ) := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ Real.exp (γ ^ 2 / 8) * Real.exp (c * γ) := mul_le_mul_of_nonneg_right this hE.le
    _ = Real.exp (c * γ) * Real.exp (γ ^ 2 / 8) := mul_comm _ _

/-- Pinsker-type lower bound: the Bernoulli rate is at least `2 (u - c)^2`. -/
lemma ber_sup_ge (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (u : ℝ) :
    ((2 * (u - c) ^ 2 : ℝ) : EReal) ≤
      ⨆ l : ℝ, ((l * u - Real.log (1 - c + c * Real.exp l) : ℝ) : EReal) := by
  refine le_trans ?_ (le_iSup _ (4 * (u - c)))
  rw [EReal.coe_le_coe_iff]
  have := ber_hoeffding c hc (4 * (u - c))
  nlinarith [this]

/-- logit increments: for `0 < θ < u < 1`, `L(u) - L(θ) ≥ 2 (u - θ)`. -/
lemma ber_logit_ge (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) (h : θ < u) :
    2 * (u - θ) ≤ (Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ)) := by
  have h1 : 1 - θ / u ≤ Real.log u - Real.log θ := by
    have := Real.log_le_sub_one_of_pos (div_pos hθ.1 hu.1)
    rw [Real.log_div hθ.1.ne' hu.1.ne'] at this; linarith
  have h2 : 1 - (1 - u) / (1 - θ) ≤ Real.log (1 - θ) - Real.log (1 - u) := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith [hu.2] : (0:ℝ) < 1 - u)
      (by linarith [hθ.2] : (0:ℝ) < 1 - θ))
    rw [Real.log_div (by linarith [hu.2]) (by linarith [hθ.2])] at this; linarith
  have e1 : 1 - θ / u = (u - θ) / u := by rw [sub_div, div_self hu.1.ne']
  have e2 : 1 - (1 - u) / (1 - θ) = (u - θ) / (1 - θ) := by
    have : (1 - θ) ≠ 0 := by linarith [hθ.2]
    field_simp; ring
  have f1 : u - θ ≤ (u - θ) / u := by
    rw [le_div_iff₀ hu.1]; nlinarith [hu.2]
  have f2 : u - θ ≤ (u - θ) / (1 - θ) := by
    rw [le_div_iff₀ (by linarith [hθ.2])]; nlinarith [hθ.1]
  linarith

lemma ber_logit_abs (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    2 * |u - θ| ≤ |(Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ))| := by
  rcases lt_trichotomy θ u with h | h | h
  · have := ber_logit_ge u θ hu hθ h
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]; exact this
  · subst h; simp
  · have := ber_logit_ge θ u hθ hu h
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]; linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem assumption1_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (a b : Fin M → ℝ) (hab : ∀ x, 0 ≤ a x ∧ b x ≤ 1) :
    Assumption1 Fam a b := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  intro x ε hε
  refine ⟨min (2 * ε ^ 2) (2 * ε), lt_min (by positivity) (by positivity), ?_⟩
  intro θ hθ u hu
  have hθ01 : 0 ≤ θ ∧ θ ≤ 1 := ⟨(hab x).1.trans hθ.1, hθ.2.trans (hab x).2⟩
  have hcθ : berC θ = θ := by
    unfold berC; rw [min_eq_right hθ01.2]; exact max_eq_right hθ01.1
  constructor
  · rw [ber_rateI Fam hF, hcθ]
    refine le_trans ?_ (ber_sup_ge θ hθ01 u)
    rw [EReal.coe_le_coe_iff]
    have : ε ^ 2 ≤ (u - θ) ^ 2 := by
      rw [← sq_abs (u - θ)]; exact pow_le_pow_left₀ hε.le hu.le 2
    linarith [min_le_left (2 * ε ^ 2) (2 * ε)]
  · intro hd
    obtain ⟨hu', hθ'⟩ := ber_effDom Fam hF x u θ hd
    rw [ber_rateD Fam hF x u θ hu' hθ']
    have := ber_logit_abs u θ hu' hθ'
    linarith [min_le_right (2 * ε ^ 2) (2 * ε)]

namespace BOLDSelect.Balance


lemma ber_rateI_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateI Fam x u θ = ((berK u θ : ℝ) : EReal) := by
  have hcθ : berC θ = θ := by
    unfold berC; rw [min_eq_right hθ.2.le]; exact max_eq_right hθ.1.le
  rw [ber_rateI Fam hFam, hcθ, ber_sup_eq θ u hθ hu]

/-- chi-square upper bound for the binary relative entropy -/
lemma berK_le (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    berK u θ ≤ (u - θ) ^ 2 / (θ * (1 - θ)) := by
  have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have h1 : Real.log u - Real.log θ ≤ u / θ - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hu.1 hθ.1)
    rwa [Real.log_div hu.1.ne' hθ.1.ne'] at this
  have h2 : Real.log (1 - u) - Real.log (1 - θ) ≤ (1 - u) / (1 - θ) - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hu1 hθ1)
    rwa [Real.log_div hu1.ne' hθ1.ne'] at this
  have e : (u - θ) ^ 2 / (θ * (1 - θ)) = u * (u / θ - 1) + (1 - u) * ((1 - u) / (1 - θ) - 1) := by
    have := hθ.1.ne'; have := hθ1.ne'
    field_simp; ring
  rw [e]; unfold berK
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hu.1.le) (mul_le_mul_of_nonneg_left h2 hu1.le)

lemma ber_logit_le (u θ r : ℝ) (hr : 0 < r) (hθ : r ≤ θ) (hu : u ≤ 1 - r) (h : θ < u) :
    (Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ)) ≤ (u - θ) * (2 / r) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hr hθ
  have hu0 : 0 < u := hθ0.trans h
  have hu1 : 0 < 1 - u := by linarith
  have hθ1 : 0 < 1 - θ := by linarith
  have h1 : Real.log u - Real.log θ ≤ u / θ - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hu0 hθ0)
    rwa [Real.log_div hu0.ne' hθ0.ne'] at this
  have h2 : Real.log (1 - θ) - Real.log (1 - u) ≤ (1 - θ) / (1 - u) - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hθ1 hu1)
    rwa [Real.log_div hθ1.ne' hu1.ne'] at this
  have e1 : u / θ - 1 = (u - θ) / θ := by rw [sub_div, div_self hθ0.ne']
  have e2 : (1 - θ) / (1 - u) - 1 = (u - θ) / (1 - u) := by
    rw [div_sub_one hu1.ne']; ring_nf
  have f1 : (u - θ) / θ ≤ (u - θ) / r := div_le_div_of_nonneg_left (by linarith) hr hθ
  have f2 : (u - θ) / (1 - u) ≤ (u - θ) / r := div_le_div_of_nonneg_left (by linarith) hr (by linarith)
  have : (u - θ) * (2 / r) = (u - θ) / r + (u - θ) / r := by ring
  linarith

lemma ber_logit_abs_le (u θ r : ℝ) (hr : 0 < r) (hθ : r ≤ θ ∧ θ ≤ 1 - r) (hu : r ≤ u ∧ u ≤ 1 - r) :
    |(Real.log u - Real.log θ) - (Real.log (1 - u) - Real.log (1 - θ))| ≤ |u - θ| * (2 / r) := by
  rcases lt_trichotomy θ u with h | h | h
  · have := ber_logit_le u θ r hr hθ.1 hu.2 h
    have := ber_logit_ge u θ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith
  · subst h; simp
  · have := ber_logit_le θ u r hr hu.1 hθ.2 h
    have := ber_logit_ge θ u ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith

lemma berK_continuousAt (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => berK p.1 p.2) (u, θ) := by
  unfold berK
  have c1 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.1) (u, θ) := continuousAt_fst.log hu.1.ne'
  have c2 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (u, θ) := continuousAt_snd.log hθ.1.ne'
  have c3 : ContinuousAt (fun p : ℝ × ℝ => Real.log (1 - p.1)) (u, θ) :=
    (continuousAt_const.sub continuousAt_fst).log (by simp; linarith [hu.2])
  have c4 : ContinuousAt (fun p : ℝ × ℝ => Real.log (1 - p.2)) (u, θ) :=
    (continuousAt_const.sub continuousAt_snd).log (by simp; linarith [hθ.2])
  exact (continuousAt_fst.mul (c1.sub c2)).add ((continuousAt_const.sub continuousAt_fst).mul (c3.sub c4))

lemma logit_continuousAt (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (Real.log p.1 - Real.log p.2) - (Real.log (1 - p.1) - Real.log (1 - p.2))) (u, θ) := by
  have c1 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.1) (u, θ) := continuousAt_fst.log hu.1.ne'
  have c2 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (u, θ) := continuousAt_snd.log hθ.1.ne'
  have c3 : ContinuousAt (fun p : ℝ × ℝ => Real.log (1 - p.1)) (u, θ) :=
    (continuousAt_const.sub continuousAt_fst).log (by simp; linarith [hu.2])
  have c4 : ContinuousAt (fun p : ℝ × ℝ => Real.log (1 - p.2)) (u, θ) :=
    (continuousAt_const.sub continuousAt_snd).log (by simp; linarith [hθ.2])
  exact (c1.sub c2).sub (c3.sub c4)

lemma unitSq_mem_nhds (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∈ 𝓝 (u, θ) :=
  prod_mem_nhds (Ioo_mem_nhds hu.1 hu.2) (Ioo_mem_nhds hθ.1 hθ.2)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem assumption2_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (a b : Fin M → ℝ) (hab : ∀ x, 0 < a x ∧ b x < 1) :
    Assumption2 Fam a b := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  intro x
  refine ⟨fun θ _ u hd => ?_, fun ε hε => ?_⟩
  · obtain ⟨hu, hθ⟩ := ber_effDom Fam hF x u θ hd
    constructor
    · have hev : (fun p : ℝ × ℝ => ((berK p.1 p.2 : ℝ) : EReal)) =ᶠ[𝓝 (u, θ)]
          (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) := by
        filter_upwards [unitSq_mem_nhds u θ hu hθ] with p hp
        exact (ber_rateI_eq Fam hF x p.1 p.2 hp.1 hp.2).symm
      exact (continuous_coe_real_ereal.continuousAt.comp (berK_continuousAt u θ hu hθ)).congr hev
    · have hev : (fun p : ℝ × ℝ =>
          (Real.log p.1 - Real.log p.2) - (Real.log (1 - p.1) - Real.log (1 - p.2))) =ᶠ[𝓝 (u, θ)]
          (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) := by
        filter_upwards [unitSq_mem_nhds u θ hu hθ] with p hp
        exact (ber_rateD Fam hF x p.1 p.2 hp.1 hp.2).symm
      exact (logit_continuousAt u θ hu hθ).congr hev
  · set m := min (a x) (1 - b x) with hm
    have hm0 : 0 < m := lt_min (hab x).1 (by linarith [(hab x).2])
    set t := min 1 (ε / 4) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ ε / 4 := min_le_right _ _
    refine ⟨m * t / 2, by positivity, fun θ hθ u hu => ?_⟩
    have hma : m ≤ a x := min_le_left _ _
    have hmb : m ≤ 1 - b x := min_le_right _ _
    have hθm : m ≤ θ ∧ θ ≤ 1 - m := ⟨hma.trans hθ.1, by linarith [hθ.2]⟩
    have hδ : m * t / 2 ≤ m / 2 := by nlinarith
    have hu' := abs_lt.1 hu
    have hum : m / 2 ≤ u ∧ u ≤ 1 - m / 2 := ⟨by linarith, by linarith⟩
    have hu01 : 0 < u ∧ u < 1 := ⟨by linarith, by linarith⟩
    have hθ01 : 0 < θ ∧ θ < 1 := ⟨by linarith, by linarith⟩
    constructor
    · rw [ber_rateI_eq Fam hF x u θ hu01 hθ01, EReal.coe_lt_coe_iff]
      refine lt_of_le_of_lt (berK_le u θ hu01 hθ01) ?_
      have hden : m * m ≤ θ * (1 - θ) := mul_le_mul hθm.1 (by linarith) hm0.le (by linarith)
      have hsq : (u - θ) ^ 2 ≤ (m * t / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu.le 2
      rw [div_lt_iff₀ (by nlinarith)]
      have : (m * t / 2) ^ 2 < ε * (m * m) := by
        have : (m * t / 2) ^ 2 = (t ^ 2 / 4) * (m * m) := by ring
        rw [this]
        apply mul_lt_mul_of_pos_right _ (by positivity)
        nlinarith
      nlinarith
    · rw [ber_rateD Fam hF x u θ hu01 hθ01]
      have := ber_logit_abs_le u θ (m / 2) (by positivity) ⟨by linarith, by linarith⟩ hum
      have h2 : |u - θ| * (2 / (m / 2)) < ε := by
        have : 2 / (m / 2) = 4 / m := by ring
        rw [this, ← mul_div_assoc, div_lt_iff₀ hm0]
        nlinarith
      linarith

namespace BOLDSelect.Balance


/-- the logit function -/
noncomputable def berL (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

lemma berL_strictMonoOn : StrictMonoOn berL (Ioo 0 1) := by
  intro θ hθ u hu h
  have := ber_logit_ge u θ hu hθ h
  unfold berL; linarith

lemma berL_sigmoid (ℓ : ℝ) :
    (0 < 1 / (1 + Real.exp (-ℓ)) ∧ 1 / (1 + Real.exp (-ℓ)) < 1) ∧
      berL (1 / (1 + Real.exp (-ℓ))) = ℓ := by
  have he := Real.exp_pos (-ℓ)
  have h1 : 0 < 1 + Real.exp (-ℓ) := by linarith
  refine ⟨⟨by positivity, by rw [div_lt_one h1]; linarith⟩, ?_⟩
  have e : 1 - 1 / (1 + Real.exp (-ℓ)) = Real.exp (-ℓ) / (1 + Real.exp (-ℓ)) := by
    field_simp; ring
  unfold berL
  rw [e, Real.log_div one_ne_zero h1.ne', Real.log_div he.ne' h1.ne', Real.log_one, Real.log_exp]
  ring

lemma ber_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1) :
    root Fam N θ x y = 1 / (1 + Real.exp (-(((N x : ℝ) * berL (θ x) + (N y : ℝ) * berL (θ y)) /
      ((N x : ℝ) + (N y : ℝ))))) := by
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  set ℓ := ((N x : ℝ) * berL (θ x) + (N y : ℝ) * berL (θ y)) / ((N x : ℝ) + (N y : ℝ)) with hℓ
  set v := 1 / (1 + Real.exp (-ℓ)) with hv
  obtain ⟨hv01, hLv⟩ := berL_sigmoid ℓ
  rw [← hv] at hv01 hLv
  -- the equation (10) in terms of logits
  have heq : ∀ u, 0 < u ∧ u < 1 →
      ((N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 ↔ berL u = ℓ) := by
    intro u hu
    rw [ber_rateD Fam hFam x u (θ x) hu hθx, ber_rateD Fam hFam y u (θ y) hu hθy]
    have e : (N x : ℝ) * ((Real.log u - Real.log (θ x)) - (Real.log (1 - u) - Real.log (1 - θ x))) +
        (N y : ℝ) * ((Real.log u - Real.log (θ y)) - (Real.log (1 - u) - Real.log (1 - θ y))) =
        ((N x : ℝ) + N y) * berL u - ((N x : ℝ) * berL (θ x) + (N y : ℝ) * berL (θ y)) := by
      unfold berL; ring
    rw [e, hℓ, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hsub : ∀ u ∈ uIcc (θ x) (θ y), 0 < u ∧ u < 1 := by
    intro u hu
    rcases le_total (θ x) (θ y) with h | h
    · rw [uIcc_of_le h] at hu; exact ⟨by linarith [hu.1, hθx.1], by linarith [hu.2, hθy.2]⟩
    · rw [uIcc_of_ge h] at hu; exact ⟨by linarith [hu.1, hθy.1], by linarith [hu.2, hθx.2]⟩
  have hmono := berL_strictMonoOn
  -- `v` lies between the two means
  have hvmem : v ∈ uIcc (θ x) (θ y) := by
    have hlo : min (berL (θ x)) (berL (θ y)) ≤ ℓ := by
      rw [hℓ, le_div_iff₀ (by positivity)]
      rcases le_total (berL (θ x)) (berL (θ y)) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hhi : ℓ ≤ max (berL (θ x)) (berL (θ y)) := by
      rw [hℓ, div_le_iff₀ (by positivity)]
      rcases le_total (berL (θ x)) (berL (θ y)) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    rw [mem_uIcc]
    rcases le_total (θ x) (θ y) with h | h
    · left
      have hl : berL (θ x) ≤ berL (θ y) := hmono.monotoneOn hθx hθy h
      rw [min_eq_left hl] at hlo; rw [max_eq_right hl] at hhi
      constructor
      · by_contra hc; rw [not_le] at hc
        have := hmono hv01 hθx hc; linarith
      · by_contra hc; rw [not_le] at hc
        have := hmono hθy hv01 hc; linarith
    · right
      have hl : berL (θ y) ≤ berL (θ x) := hmono.monotoneOn hθy hθx h
      rw [min_eq_right hl] at hlo; rw [max_eq_left hl] at hhi
      constructor
      · by_contra hc; rw [not_le] at hc
        have := hmono hv01 hθy hc; linarith
      · by_contra hc; rw [not_le] at hc
        have := hmono hθx hv01 hc; linarith
  have hex : ∃ u ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
    ⟨v, hvmem, (heq v hv01).2 hLv⟩
  unfold root
  rw [dif_pos hex]
  obtain ⟨hmem, hspec⟩ := hex.choose_spec
  have h01 := hsub _ hmem
  have hL := (heq _ h01).1 hspec
  exact hmono.injOn h01 hv01 (hL.trans hLv.symm)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem root_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1) :
    root Fam N θ x y = 1 / (1 + Real.exp (-(((N x : ℝ) *
      (Real.log (θ x) - Real.log (1 - θ x)) + (N y : ℝ) * (Real.log (θ y) - Real.log (1 - θ y))) /
      ((N x : ℝ) + (N y : ℝ))))) := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  exact ber_root Fam hF N θ x y hx hy hθx hθy

namespace BOLDSelect.Balance


lemma berK_nonneg (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) : 0 ≤ berK u θ := by
  have h := ber_sup_eq θ u hθ hu
  have h0 := le_iSup (fun l : ℝ => ((l * u - Real.log (1 - θ + θ * Real.exp l) : ℝ) : EReal)) 0
  rw [h] at h0
  simp only [zero_mul, Real.exp_zero, mul_one, sub_add_cancel, Real.log_one, sub_zero] at h0
  exact_mod_cast h0

lemma ber_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u θ : ℝ)
    (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x u θ = ENNReal.ofReal (berK u θ) := by
  unfold rateE
  rw [ber_rateI_eq Fam hFam x u θ hu hθ, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem gammaRate_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1) :
    let u := 1 / (1 + Real.exp (-(((N x : ℝ) *
      (Real.log (θ x) - Real.log (1 - θ x)) + (N y : ℝ) * (Real.log (θ y) - Real.log (1 - θ y))) /
      ((N x : ℝ) + (N y : ℝ)))))
    gammaRate Fam N θ x y = ENNReal.ofReal
      ((N x : ℝ) * (u * Real.log (u / θ x) + (1 - u) * Real.log ((1 - u) / (1 - θ x))) +
       (N y : ℝ) * (u * Real.log (u / θ y) + (1 - u) * Real.log ((1 - u) / (1 - θ y)))) := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  intro u
  have hroot : root Fam N θ x y = u := ber_root Fam hF N θ x y hx hy hθx hθy
  have hu : 0 < u ∧ u < 1 := (berL_sigmoid _).1
  clear_value u
  have hk : ∀ t, 0 < t ∧ t < 1 →
      u * Real.log (u / t) + (1 - u) * Real.log ((1 - u) / (1 - t)) = berK u t := by
    intro t ht
    unfold berK
    rw [Real.log_div hu.1.ne' ht.1.ne', Real.log_div (by linarith [hu.2]) (by linarith [ht.2])]
  unfold gammaRate
  rw [hroot, ber_rateE Fam hF x u (θ x) hu hθx, ber_rateE Fam hF y u (θ y) hu hθy, hk _ hθx, hk _ hθy,
    ← ENNReal.ofReal_natCast (N x), ← ENNReal.ofReal_natCast (N y),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (berK_nonneg _ _ hu hθx))
      (mul_nonneg (by positivity) (berK_nonneg _ _ hu hθy))]

namespace BOLDSelect.Balance


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (hN : ∀ x, 0 < N x) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x ∧ θ x < 1)
    (b : Fin M) (U : Fin M → ℝ)
    (hU : ∀ x, U x = 1 / (1 + Real.exp (-(((N b : ℝ) *
      (Real.log (θ b) - Real.log (1 - θ b)) + (N x : ℝ) * (Real.log (θ x) - Real.log (1 - θ x))) /
      ((N b : ℝ) + (N x : ℝ)))))) :
    balanceSum Fam N θ b = ∑ x ∈ Finset.univ.erase b,
      ENNReal.ofReal (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
        ENNReal.ofReal (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x))) := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  unfold balanceSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have hroot : root Fam N θ b x = U x := by
    rw [hU x]; exact ber_root Fam hF N θ b x (hN b) (hN x) (hθ b) (hθ x)
  have hu : 0 < U x ∧ U x < 1 := by rw [hU x]; exact (berL_sigmoid _).1
  have hk : ∀ t, 0 < t ∧ t < 1 →
      U x * Real.log (U x / t) + (1 - U x) * Real.log ((1 - U x) / (1 - t)) = berK (U x) t := by
    intro t ht
    unfold berK
    rw [Real.log_div hu.1.ne' ht.1.ne', Real.log_div (by linarith [hu.2]) (by linarith [ht.2])]
  rw [hroot, ber_rateE Fam hF b (U x) (θ b) hu (hθ b), ber_rateE Fam hF x (U x) (θ x) hu (hθ x),
    hk _ (hθ b), hk _ (hθ x)]
