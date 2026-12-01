-- Prove2me | solution 1 for BOLDSelect.Balance.assumption3_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:58:11.454164+00:00
-- url     : https://prove2.me/submissions/db6840da-390b-4b73-aa26-e5e5054c06ed

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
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

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)) :
    Assumption3 Fam := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  intro x y
  refine ⟨1, one_pos, fun u θ _ hx hy => ?_⟩
  obtain ⟨hu, hθ⟩ := ber_effDom Fam hF x u θ hx
  rw [ber_rateD Fam hF x u θ hu hθ, ber_rateD Fam hF y θ u hθ hu, one_mul]
  apply le_of_eq
  rw [← abs_neg]
  congr 1
  ring
