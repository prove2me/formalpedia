-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_window_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:37:02.188709+00:00
-- url     : https://prove2.me/submissions/3bfa6757-a7c8-4af9-805a-fb445971c0f2

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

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


noncomputable def berL (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

lemma berL_strictMonoOn : StrictMonoOn berL (Ioo 0 1) := by
  intro θ hθ u hu h
  have := ber_logit_ge u θ hu hθ h
  unfold berL; linarith



lemma bv_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bv_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part v t hv.1 ht.1
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part_lt v t hv.1 ht.1 hne
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bv_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

noncomputable def bv_lg (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

noncomputable def bv_w (t : ℝ × ℝ × ℝ) : ℝ := (1 - t.1) * bv_lg t.2.1 + t.1 * bv_lg t.2.2

noncomputable def bv_U (t : ℝ × ℝ × ℝ) : ℝ := 1 / (1 + Real.exp (-(bv_w t)))

noncomputable def bv_K (v θ : ℝ) : ℝ := v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))

noncomputable def bv_F (t : ℝ × ℝ × ℝ) : ℝ := bv_K (bv_U t) t.2.1 / bv_K (bv_U t) t.2.2

lemma bv_U_mem (t : ℝ × ℝ × ℝ) : (0 < bv_U t ∧ bv_U t < 1) ∧ Real.log (bv_U t / (1 - bv_U t)) = bv_w t :=
  bv_logit (bv_w t) (bv_U t) (by unfold bv_U; rw [one_div])

lemma bv_lg_eq (p : ℝ) (hp : 0 < p ∧ p < 1) : Real.log (p / (1 - p)) = bv_lg p := by
  unfold bv_lg; rw [Real.log_div hp.1.ne' (by linarith [hp.2])]

lemma bv_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma bv_ne2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1 ∧ t.2.1 < 1) (hq : 0 < t.2.2 ∧ t.2.2 < 1)
    (hpq : t.2.1 ≠ t.2.2) (hl : t.1 < 1) : bv_U t ≠ t.2.2 := by
  intro h
  have h1 := (bv_U_mem t).2
  rw [h, bv_lg_eq _ hq] at h1
  unfold bv_w at h1
  have : (1 - t.1) * (bv_lg t.2.1 - bv_lg t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · apply hpq
    exact berL_strictMonoOn.injOn ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩ (by unfold berL; unfold bv_lg at h2; linarith)

lemma bv_U_zero (p q : ℝ) (hp : 0 < p ∧ p < 1) : bv_U (0, p, q) = p := by
  obtain ⟨hU, hUl⟩ := bv_U_mem (0, p, q)
  have hw : bv_w (0, p, q) = bv_lg p := by unfold bv_w; dsimp only; ring
  rw [hw, ← bv_lg_eq p hp] at hUl
  have := berL_strictMonoOn.injOn ⟨hU.1, hU.2⟩ ⟨hp.1, hp.2⟩ (by
    unfold berL; rw [← Real.log_div hU.1.ne' (by linarith [hU.2]),
      ← Real.log_div hp.1.ne' (by linarith [hp.2])]; exact hUl)
  exact this

lemma bv_F_zero (p q : ℝ) (hp : 0 < p ∧ p < 1) : bv_F (0, p, q) = 0 := by
  unfold bv_F
  rw [bv_U_zero p q hp]
  have : bv_K p p = 0 := by
    unfold bv_K; rw [div_self hp.1.ne', div_self (by linarith [hp.2] : (1 : ℝ) - p ≠ 0), Real.log_one]; ring
  rw [this, zero_div]

lemma bv_cont2 (t : ℝ × ℝ × ℝ) (hp : 0 < t.2.1 ∧ t.2.1 < 1) (hq0' : 0 < t.2.2 ∧ t.2.2 < 1)
    (hpq : t.2.1 ≠ t.2.2) (hl : t.1 < 1) : ContinuousAt bv_F t := by
  have hq : 0 < t.2.2 := hq0'.1
  have hp1 : t.2.1 < 1 := hp.2
  have hp0 : t.2.1 ≠ 0 := hp.1.ne'
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp10 : 1 - t.2.1 ≠ 0 := by linarith
  have hq10 : 1 - t.2.2 ≠ 0 := by linarith [hq0'.2]
  have hp' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hlp : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.1) t :=
    (hp'.log hp0).sub ((continuousAt_const.sub hp').log hp10)
  have hlq : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.2) t :=
    (hq'.log hq0).sub ((continuousAt_const.sub hq').log hq10)
  have hw : ContinuousAt bv_w t := ((continuousAt_const.sub hf).mul hlp).add (hf.mul hlq)
  have hden : 1 + Real.exp (-(bv_w t)) ≠ 0 := by positivity
  have hU : ContinuousAt bv_U t := continuousAt_const.div (continuousAt_const.add hw.neg.rexp) hden
  obtain ⟨⟨hU0, hU1⟩, -⟩ := bv_U_mem t
  have hK : ∀ (g : ℝ × ℝ × ℝ → ℝ), ContinuousAt g t → 0 < g t → g t < 1 →
      ContinuousAt (fun s => bv_K (bv_U s) (g s)) t := by
    intro g hg hg0 hg1
    exact (hU.mul ((hU.div hg hg0.ne').log (div_ne_zero hU0.ne' hg0.ne'))).add
      ((continuousAt_const.sub hU).mul (((continuousAt_const.sub hU).div
        (continuousAt_const.sub hg) (show (1 : ℝ) - g t ≠ 0 by linarith)).log
        (div_ne_zero (show (1 : ℝ) - bv_U t ≠ 0 by linarith) (show (1 : ℝ) - g t ≠ 0 by linarith))))
  have hd : bv_K (bv_U t) t.2.2 ≠ 0 :=
    (bv_K_pos _ _ ⟨hU0, hU1⟩ hq0' (bv_ne2 t hp hq0' hpq hl)).ne'
  exact (hK _ hp' hp.1 hp1).div (hK _ hq' hq hq0'.2) hd

lemma bv_ne (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hp1 : t.2.1 < 1)
    (hl : t.1 < 1) : bv_U t ≠ t.2.2 := by
  intro h
  have h1 := (bv_U_mem t).2
  rw [h, bv_lg_eq _ ⟨hq, by linarith⟩] at h1
  have hlt : bv_lg t.2.2 < bv_lg t.2.1 := by
    rw [← bv_lg_eq _ ⟨hq, by linarith⟩, ← bv_lg_eq _ ⟨by linarith, hp1⟩]
    apply Real.log_lt_log (div_pos hq (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  unfold bv_w at h1
  have : (1 - t.1) * (bv_lg t.2.1 - bv_lg t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · linarith

noncomputable def bu_psi (v θ : ℝ) : ℝ := v * Real.log (v / θ) - v + θ

lemma bu_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bu_psi_up (θ a b : ℝ) (hθ : 0 < θ) (ha : θ ≤ a) (hab : a < b) :
    bu_psi a θ < bu_psi b θ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 := bu_part_lt b a hb0 ha0 hab.ne'
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  have h2 : Real.log θ ≤ Real.log a := Real.log_le_log hθ ha
  have h3 : 0 ≤ (b - a) * (Real.log a - Real.log θ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bu_psi_down (θ a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb : b ≤ θ) :
    bu_psi b θ < bu_psi a θ := by
  have hb0 : 0 < b := by linarith
  have hθ : 0 < θ := by linarith
  have h1 := bu_part_lt a b ha0 hb0 hab.ne
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : Real.log b ≤ Real.log θ := Real.log_le_log hb0 hb
  have h3 : 0 ≤ (b - a) * (Real.log θ - Real.log b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bv_K_eq (v θ : ℝ) : bv_K v θ = bu_psi v θ + bu_psi (1 - v) (1 - θ) := by
  unfold bv_K bu_psi; ring

lemma bv_K_up (θ a b : ℝ) (hθ : 0 < θ) (ha : θ ≤ a) (hab : a < b) (hb : b < 1) :
    bv_K a θ < bv_K b θ := by
  rw [bv_K_eq, bv_K_eq]
  have h1 := bu_psi_up θ a b hθ ha hab
  have h2 := bu_psi_down (1 - θ) (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
  linarith

lemma bv_K_down (θ a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb : b ≤ θ) (hθ : θ < 1) :
    bv_K b θ < bv_K a θ := by
  rw [bv_K_eq, bv_K_eq]
  have h1 := bu_psi_down θ a b ha0 hab hb
  have h2 := bu_psi_up (1 - θ) (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
  linarith

lemma bv_F_nonneg (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2 ∧ t.2.2 < 1) (hp : 0 < t.2.1 ∧ t.2.1 < 1) :
    0 ≤ bv_F t :=
  div_nonneg (bv_K_nonneg _ _ (bv_U_mem t).1 hp) (bv_K_nonneg _ _ (bv_U_mem t).1 hq)

lemma bv_Fmono (l l' p q : ℝ) (hl : 0 ≤ l) (hll : l < l') (hl' : l' < 1) (hq : 0 < q)
    (hqp : q < p) (hp1 : p < 1) : bv_F (l, p, q) < bv_F (l', p, q) := by
  have hlg : bv_lg q < bv_lg p := by
    rw [← bv_lg_eq _ ⟨hq, by linarith⟩, ← bv_lg_eq _ ⟨by linarith, hp1⟩]
    apply Real.log_lt_log (div_pos hq (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hw : bv_w (l', p, q) < bv_w (l, p, q) := by
    unfold bv_w; dsimp only; nlinarith
  have hwp : bv_w (l, p, q) ≤ bv_lg p := by unfold bv_w; dsimp only; nlinarith
  have hwq : bv_lg q ≤ bv_w (l', p, q) := by unfold bv_w; dsimp only; nlinarith
  obtain ⟨hU, hUl⟩ := bv_U_mem (l, p, q)
  obtain ⟨hU', hUl'⟩ := bv_U_mem (l', p, q)
  set U := bv_U (l, p, q) with hUd
  set U' := bv_U (l', p, q) with hUd'
  have hUU : U' < U := bv_mono U' U hU' hU (by rw [hUl, hUl']; exact hw)
  have hUp : U ≤ p := by
    by_contra h
    push_neg at h
    have := bv_mono p U ⟨by linarith, hp1⟩ hU
    have h2 : Real.log (U / (1 - U)) ≤ Real.log (p / (1 - p)) := by
      rw [hUl, bv_lg_eq _ ⟨by linarith, hp1⟩]; exact hwp
    have h3 : Real.log (p / (1 - p)) < Real.log (U / (1 - U)) := by
      apply Real.log_lt_log (div_pos (by linarith) (by linarith))
      rw [div_lt_div_iff₀ (by linarith) (by linarith [hU.2])]; nlinarith
    linarith
  have hUq : q ≤ U' := by
    by_contra h
    push_neg at h
    have h2 : Real.log (q / (1 - q)) ≤ Real.log (U' / (1 - U')) := by
      rw [hUl', bv_lg_eq _ ⟨hq, by linarith⟩]; exact hwq
    have h3 : Real.log (U' / (1 - U')) < Real.log (q / (1 - q)) := by
      apply Real.log_lt_log (div_pos hU'.1 (by linarith [hU'.2]))
      rw [div_lt_div_iff₀ (by linarith [hU'.2]) (by linarith)]; nlinarith
    linarith
  have hne' : U' ≠ q := bv_ne (l', p, q) hq hqp hp1 hl'
  have hne : U ≠ q := bv_ne (l, p, q) hq hqp hp1 (by linarith)
  have hd' : 0 < bv_K U' q := bv_K_pos _ _ hU' ⟨hq, by linarith⟩ hne'
  have hd : 0 < bv_K U q := bv_K_pos _ _ hU ⟨hq, by linarith⟩ hne
  have hn : 0 ≤ bv_K U p := bv_K_nonneg _ _ hU ⟨by linarith, hp1⟩
  have h1 : bv_K U p < bv_K U' p := bv_K_down p U' U hU'.1 hUU hUp hp1
  have h2 : bv_K U' q < bv_K U q := bv_K_up q U' U hq hUq hUU hU.2
  show bv_K U p / bv_K U q < bv_K U' p / bv_K U' q
  rw [div_lt_div_iff₀ hd hd']
  calc bv_K U p * bv_K U' q ≤ bv_K U p * bv_K U q :=
        mul_le_mul_of_nonneg_left h2.le hn
    _ < bv_K U' p * bv_K U q := mul_lt_mul_of_pos_right h1 hd


/-- if only `x` has been sampled, the solution of (10) is `θ x`. -/
lemma mv_root0 {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hpx : 0 < θ x ∧ θ x < 1)
    (hpy : 0 < θ y ∧ θ y < 1) (h0 : N y = 0) (hx : 0 < N x) :
    root Fam N θ x y = θ x := by
  have hF' : ∀ z θ, Fam z θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := fun z θ => hFam z θ
  have hy0 : (N y : ℝ) = 0 := by rw [h0, Nat.cast_zero]
  have hex : ∃ u ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
    refine ⟨θ x, left_mem_uIcc, ?_⟩
    rw [hy0, ber_rateD Fam hF' x _ _ hpx hpx]; ring
  unfold root
  rw [dif_pos hex]
  obtain ⟨hmem, heq⟩ := hex.choose_spec
  set u := hex.choose with hu
  have hu01 : 0 < u ∧ u < 1 := by
    rcases le_total (θ x) (θ y) with hle | hle
    · rw [uIcc_of_le hle] at hmem; exact ⟨by linarith [hmem.1, hpx.1], by linarith [hmem.2, hpy.2]⟩
    · rw [uIcc_of_ge hle] at hmem; exact ⟨by linarith [hmem.1, hpy.1], by linarith [hmem.2, hpx.2]⟩
  rw [hy0, zero_mul, add_zero, ber_rateD Fam hF' x _ _ hu01 hpx] at heq
  have hx0 : (N x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hL' : berL u = berL (θ x) := by
    have := (mul_eq_zero.mp heq).resolve_left hx0
    unfold berL; linarith
  exact berL_strictMonoOn.injOn ⟨hu01.1, hu01.2⟩ ⟨hpx.1, hpx.2⟩ hL'

/-- if only `y` has been sampled, the solution of (10) is `θ y`. -/
lemma mv_root0' {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hpx : 0 < θ x ∧ θ x < 1)
    (hpy : 0 < θ y ∧ θ y < 1) (h0 : N x = 0) (hy : 0 < N y) :
    root Fam N θ x y = θ y := by
  have hF' : ∀ z θ, Fam z θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := fun z θ => hFam z θ
  have hx0 : (N x : ℝ) = 0 := by rw [h0, Nat.cast_zero]
  have hex : ∃ u ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
    refine ⟨θ y, right_mem_uIcc, ?_⟩
    rw [hx0, ber_rateD Fam hF' y _ _ hpy hpy]; ring
  unfold root
  rw [dif_pos hex]
  obtain ⟨hmem, heq⟩ := hex.choose_spec
  set u := hex.choose with hu
  have hu01 : 0 < u ∧ u < 1 := by
    rcases le_total (θ x) (θ y) with hle | hle
    · rw [uIcc_of_le hle] at hmem; exact ⟨by linarith [hmem.1, hpx.1], by linarith [hmem.2, hpy.2]⟩
    · rw [uIcc_of_ge hle] at hmem; exact ⟨by linarith [hmem.1, hpy.1], by linarith [hmem.2, hpx.2]⟩
  rw [hx0, zero_mul, zero_add, ber_rateD Fam hF' y _ _ hu01 hpy] at heq
  have hy0 : (N y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hL' : berL u = berL (θ y) := by
    have := (mul_eq_zero.mp heq).resolve_left hy0
    unfold berL; linarith
  exact berL_strictMonoOn.injOn ⟨hu01.1, hu01.2⟩ ⟨hpy.1, hpy.2⟩ hL'


lemma bw_root_mem {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hpx : 0 < θ x ∧ θ x < 1)
    (hpy : 0 < θ y ∧ θ y < 1) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) := by
  rcases Nat.eq_zero_or_pos (N x) with hx0 | hx
  · rcases Nat.eq_zero_or_pos (N y) with hy0 | hy
    · have hex : ∃ u ∈ uIcc (θ x) (θ y),
          (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
        ⟨θ x, left_mem_uIcc, by rw [hx0, hy0]; simp⟩
      unfold root
      rw [dif_pos hex]
      exact hex.choose_spec.1
    · rw [mv_root0' Fam hFam N θ x y hpx hpy hx0 hy]; exact right_mem_uIcc
  rcases Nat.eq_zero_or_pos (N y) with hy0 | hy
  · rw [mv_root0 Fam hFam N θ x y hpx hpy hy0 hx]; exact left_mem_uIcc
  rw [root_bernoulli Fam hFam N θ x y hx hy hpx hpy]
  set A : ℝ := (N x : ℝ)
  set B : ℝ := (N y : ℝ)
  have hA0 : 0 < A := Nat.cast_pos.mpr hx
  have hB0 : 0 < B := Nat.cast_pos.mpr hy
  set W : ℝ := (A * (Real.log (θ x) - Real.log (1 - θ x)) +
    B * (Real.log (θ y) - Real.log (1 - θ y))) / (A + B) with hW
  set U : ℝ := 1 / (1 + Real.exp (-W)) with hU
  obtain ⟨hU01, hlogit⟩ := bv_logit W U (by rw [hU, one_div])
  have key : (A + B) * W = A * (Real.log (θ x) - Real.log (1 - θ x)) +
      B * (Real.log (θ y) - Real.log (1 - θ y)) := by
    rw [hW]; field_simp
  have hLU : berL U = W := by
    unfold berL; rw [← hlogit, Real.log_div hU01.1.ne' (by linarith [hU01.2])]
  have hmU : U ∈ Ioo (0 : ℝ) 1 := ⟨hU01.1, hU01.2⟩
  have hmx : θ x ∈ Ioo (0 : ℝ) 1 := ⟨hpx.1, hpx.2⟩
  have hmy : θ y ∈ Ioo (0 : ℝ) 1 := ⟨hpy.1, hpy.2⟩
  have ex : berL (θ x) = Real.log (θ x) - Real.log (1 - θ x) := rfl
  have ey : berL (θ y) = Real.log (θ y) - Real.log (1 - θ y) := rfl
  rcases le_total (θ x) (θ y) with h | h
  · have hl : berL (θ x) ≤ berL (θ y) := berL_strictMonoOn.monotoneOn hmx hmy h
    rw [uIcc_of_le h]
    constructor
    · apply (berL_strictMonoOn.le_iff_le hmx hmU).1
      rw [hLU]; rw [ex, ey] at hl; rw [ex]; nlinarith
    · apply (berL_strictMonoOn.le_iff_le hmU hmy).1
      rw [hLU]; rw [ex, ey] at hl; rw [ey]; nlinarith
  · have hl : berL (θ y) ≤ berL (θ x) := berL_strictMonoOn.monotoneOn hmy hmx h
    rw [uIcc_of_ge h]
    constructor
    · apply (berL_strictMonoOn.le_iff_le hmy hmU).1
      rw [hLU]; rw [ex, ey] at hl; rw [ey]; nlinarith
    · apply (berL_strictMonoOn.le_iff_le hmU hmx).1
      rw [hLU]; rw [ex, ey] at hl; rw [ex]; nlinarith

lemma bw_mem01 (p q u : ℝ) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hu : u ∈ uIcc p q) :
    0 < u ∧ u < 1 := by
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hu; exact ⟨by linarith [hu.1, hp.1], by linarith [hu.2, hq.2]⟩
  · rw [uIcc_of_ge h] at hu; exact ⟨by linarith [hu.1, hq.1], by linarith [hu.2, hp.2]⟩

lemma bw_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hpx : 0 < θ x ∧ θ x < 1)
    (hpy : 0 < θ y ∧ θ y < 1) :
    gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * bv_K (root Fam N θ x y) (θ x) +
      (N y : ℝ) * bv_K (root Fam N θ x y) (θ y)) := by
  have hu := bw_mem01 _ _ _ hpx hpy (bw_root_mem Fam hFam N θ x y hpx hpy)
  have r1 : rateE Fam x (root Fam N θ x y) (θ x) = ENNReal.ofReal (bv_K (root Fam N θ x y) (θ x)) :=
    bv_rate Fam hFam x _ _ hu hpx
  have r2 : rateE Fam y (root Fam N θ x y) (θ y) = ENNReal.ofReal (bv_K (root Fam N θ x y) (θ y)) :=
    bv_rate Fam hFam y _ _ hu hpy
  have k1 : 0 ≤ bv_K (root Fam N θ x y) (θ x) := bv_K_nonneg _ _ hu hpx
  have k2 : 0 ≤ bv_K (root Fam N θ x y) (θ y) := bv_K_nonneg _ _ hu hpy
  unfold gammaRate
  rw [r1, r2,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) k1)
      (mul_nonneg (Nat.cast_nonneg _) k2),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma bw_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hpx : 0 < θ x ∧ θ x < 1)
    (hpy : 0 < θ y ∧ θ y < 1) (v : ℝ) (hv01 : 0 < v ∧ v < 1) :
    gammaRate Fam N θ x y ≤ ENNReal.ofReal ((N x : ℝ) * bv_K v (θ x) + (N y : ℝ) * bv_K v (θ y)) := by
  have hKx : 0 ≤ bv_K v (θ x) := bv_K_nonneg v (θ x) hv01 hpx
  have hKy : 0 ≤ bv_K v (θ y) := bv_K_nonneg v (θ y) hv01 hpy
  have hzero : ∀ p : ℝ, 0 < p ∧ p < 1 → bv_K p p = 0 := by
    intro p hp
    unfold bv_K
    rw [div_self hp.1.ne', div_self (by linarith [hp.2] : (1 : ℝ) - p ≠ 0), Real.log_one]; ring
  rcases Nat.eq_zero_or_pos (N x) with hx0 | hx
  · rcases Nat.eq_zero_or_pos (N y) with hy0 | hy
    · unfold gammaRate; rw [hx0, hy0]; simp
    · rw [bw_eq Fam hFam N θ x y hpx hpy, mv_root0' Fam hFam N θ x y hpx hpy hx0 hy, hzero _ hpy, hx0]
      apply ENNReal.ofReal_le_ofReal
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) hKy
  rcases Nat.eq_zero_or_pos (N y) with hy0 | hy
  · rw [bw_eq Fam hFam N θ x y hpx hpy, mv_root0 Fam hFam N θ x y hpx hpy hy0 hx, hzero _ hpx, hy0]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hKx
  have hg := gammaRate_bernoulli Fam hFam N θ x y hx hy hpx hpy
  set A : ℝ := (N x : ℝ) with hA
  set B : ℝ := (N y : ℝ) with hB
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast hx
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast hy
  set W : ℝ := (A * (Real.log (θ x) - Real.log (1 - θ x)) +
    B * (Real.log (θ y) - Real.log (1 - θ y))) / (A + B) with hW
  set U : ℝ := 1 / (1 + Real.exp (-W)) with hU
  dsimp only at hg
  obtain ⟨hU01, hlogit⟩ := bv_logit W U (by rw [hU, one_div])
  have key : (A + B) * W = A * (Real.log (θ x) - Real.log (1 - θ x)) +
      B * (Real.log (θ y) - Real.log (1 - θ y)) := by
    rw [hW]; field_simp
  have hU1 : 0 < 1 - U := by linarith [hU01.2]
  have hv1 : 0 < 1 - v := by linarith [hv01.2]
  have hx1 : 0 < 1 - θ x := by linarith [hpx.2]
  have hy1 : 0 < 1 - θ y := by linarith [hpy.2]
  rw [Real.log_div hU01.1.ne' hU1.ne'] at hlogit
  have hK := bv_K_nonneg v U hv01 hU01
  rw [hg]
  apply ENNReal.ofReal_le_ofReal
  unfold bv_K at hK ⊢
  rw [Real.log_div hv01.1.ne' hU01.1.ne', Real.log_div hv1.ne' hU1.ne'] at hK
  rw [Real.log_div hU01.1.ne' hpx.1.ne', Real.log_div hU1.ne' hx1.ne',
    Real.log_div hU01.1.ne' hpy.1.ne', Real.log_div hU1.ne' hy1.ne',
    Real.log_div hv01.1.ne' hpx.1.ne', Real.log_div hv1.ne' hx1.ne',
    Real.log_div hv01.1.ne' hpy.1.ne', Real.log_div hv1.ne' hy1.ne']
  have e : (A * (v * (Real.log v - Real.log (θ x)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ x))) +
      B * (v * (Real.log v - Real.log (θ y)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ y)))) -
      (A * (U * (Real.log U - Real.log (θ x)) + (1 - U) * (Real.log (1 - U) - Real.log (1 - θ x))) +
      B * (U * (Real.log U - Real.log (θ y)) + (1 - U) * (Real.log (1 - U) - Real.log (1 - θ y)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * (A + B) * hlogit + (v - U) * key
  nlinarith [mul_nonneg (add_pos hA0 hB0).le hK]

/-- the Bernoulli divergence is bounded and uniformly continuous on a compact box inside `(0,1)²`. -/
lemma bw_box (p q c d : ℝ) (hp : 0 < p) (hq : q < 1) (hc : 0 < c) (hd : d < 1) :
    (∃ B : ℝ, ∀ v ∈ Icc p q, ∀ s ∈ Icc c d, bv_K v s ≤ B) ∧
      ∀ η > 0, ∃ δ > 0, ∀ v ∈ Icc p q, ∀ s ∈ Icc c d, ∀ v' ∈ Icc p q, ∀ s' ∈ Icc c d,
        |v - v'| < δ → |s - s'| < δ → |bv_K v s - bv_K v' s'| < η := by
  set K := Icc p q ×ˢ Icc c d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => bv_K z.1 z.2) K := by
    intro z hz
    have h1 : z.1 ≠ 0 := by linarith [hz.1.1]
    have h2 : z.2 ≠ 0 := by linarith [hz.2.1]
    have h3 : 1 - z.1 ≠ 0 := by linarith [hz.1.2]
    have h4 : 1 - z.2 ≠ 0 := by linarith [hz.2.2]
    have hf : ContinuousAt (fun w : ℝ × ℝ => w.1) z := continuous_fst.continuousAt
    have hs : ContinuousAt (fun w : ℝ × ℝ => w.2) z := continuous_snd.continuousAt
    have hf' : ContinuousAt (fun w : ℝ × ℝ => 1 - w.1) z := continuousAt_const.sub hf
    have hs' : ContinuousAt (fun w : ℝ × ℝ => 1 - w.2) z := continuousAt_const.sub hs
    exact ((hf.mul ((hf.div hs h2).log (div_ne_zero h1 h2))).add
      (hf'.mul ((hf'.div hs' h4).log (div_ne_zero h3 h4)))).continuousWithinAt
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨B, fun v hv s hs => (le_abs_self _).trans (by
      have := hB (v, s) ⟨hv, hs⟩; rwa [Real.norm_eq_abs] at this)⟩
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hcont)
      η hη
    refine ⟨δ, hδ, fun v hv s hs v' hv' s' hs' h1 h2 => ?_⟩
    have := h (v, s) ⟨hv, hs⟩ (v', s') ⟨hv', hs'⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
    rwa [Real.dist_eq] at this

lemma sampleCount_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
    sampleCount xs n z ≤ sampleCount xs t z + (n - t) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) z = sampleCount xs n z + if xs n = z then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsucc]
    split_ifs <;> omega

lemma sampleCount_mono' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma sampleCount_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- clamp of a point of one segment onto a nearby segment -/
lemma clamp_near (a b a' b' u δ : ℝ) (hu : u ∈ uIcc a b) (ha : |a - a'| < δ) (hb : |b - b'| < δ) :
    max (min a' b') (min u (max a' b')) ∈ uIcc a' b' ∧
      |max (min a' b') (min u (max a' b')) - u| < δ := by
  have hL : min a' b' ≤ max a' b' := min_le_max
  refine ⟨?_, ?_⟩
  · rw [uIcc]
    exact ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  · rw [mem_uIcc] at hu
    rw [abs_lt] at ha hb ⊢
    have h1 : min a' b' < u + δ := by
      rcases hu with hu | hu
      · exact (min_le_left _ _).trans_lt (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    have h2 : u - δ < max a' b' := by
      rcases hu with hu | hu
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    constructor
    · have : u - δ < max (min a' b') (min u (max a' b')) :=
        lt_max_of_lt_right (lt_min (by linarith) h2)
      linarith
    · have : max (min a' b') (min u (max a' b')) < u + δ :=
        max_lt h1 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      linarith


lemma bw_compare {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x y : Fin M) (lo hi cx dx cy dy : ℝ) (hlo : 0 < lo) (hhi : hi < 1)
    (hlx : Icc cx dx ⊆ Icc lo hi) (hly : Icc cy dy ⊆ Icc lo hi)
    (B η δ : ℝ) (hη : 0 ≤ η)
    (hBx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, bv_K v s ≤ B)
    (hBy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, bv_K v s ≤ B)
    (hcx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cx dx,
      |v - v'| < δ → |s - s'| < δ → |bv_K v s - bv_K v' s'| < η)
    (hcy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cy dy,
      |v - v'| < δ → |s - s'| < δ → |bv_K v s - bv_K v' s'| < η)
    (N1 N2 : Fin M → ℕ) (θ1 θ2 : Fin M → ℝ)
    (h1x : θ1 x ∈ Icc cx dx) (h1y : θ1 y ∈ Icc cy dy)
    (h2x : θ2 x ∈ Icc cx dx) (h2y : θ2 y ∈ Icc cy dy)
    (hδx : |θ1 x - θ2 x| < δ) (hδy : |θ1 y - θ2 y| < δ)
    (K L : ℝ) (hK : 0 ≤ K)
    (hKx : (N2 x : ℝ) ≤ N1 x + K) (hKy : (N2 y : ℝ) ≤ N1 y + K)
    (hLx : (N1 x : ℝ) ≤ L) (hLy : (N1 y : ℝ) ≤ L) :
    gammaRate Fam N2 θ2 x y ≤
      gammaRate Fam N1 θ1 x y + ENNReal.ofReal (2 * L * η + 2 * K * (B + η)) := by
  have hseg : ∀ θ : Fin M → ℝ, θ x ∈ Icc cx dx → θ y ∈ Icc cy dy →
      ∀ u ∈ uIcc (θ x) (θ y), u ∈ Icc lo hi := by
    intro θ hx hy u hu
    rcases mem_uIcc.1 hu with h | h
    · exact ⟨by linarith [h.1, (hlx hx).1], by linarith [h.2, (hly hy).2]⟩
    · exact ⟨by linarith [h.1, (hly hy).1], by linarith [h.2, (hlx hx).2]⟩
  have p1x : 0 < θ1 x ∧ θ1 x < 1 := ⟨by linarith [(hlx h1x).1], by linarith [(hlx h1x).2]⟩
  have p1y : 0 < θ1 y ∧ θ1 y < 1 := ⟨by linarith [(hly h1y).1], by linarith [(hly h1y).2]⟩
  have p2x : 0 < θ2 x ∧ θ2 x < 1 := ⟨by linarith [(hlx h2x).1], by linarith [(hlx h2x).2]⟩
  have p2y : 0 < θ2 y ∧ θ2 y < 1 := ⟨by linarith [(hly h2y).1], by linarith [(hly h2y).2]⟩
  set u1 := root Fam N1 θ1 x y
  have hu1 : u1 ∈ uIcc (θ1 x) (θ1 y) := bw_root_mem Fam hFam N1 θ1 x y p1x p1y
  have hu1' := hseg θ1 h1x h1y u1 hu1
  obtain ⟨hv, hvd⟩ := clamp_near (θ1 x) (θ1 y) (θ2 x) (θ2 y) u1 δ hu1 hδx hδy
  set v := max (min (θ2 x) (θ2 y)) (min u1 (max (θ2 x) (θ2 y)))
  have hv' := hseg θ2 h2x h2y v hv
  have hv0 : 0 < v ∧ v < 1 := ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
  have hu0 : 0 < u1 ∧ u1 < 1 := ⟨by linarith [hu1'.1], by linarith [hu1'.2]⟩
  have hΓ1 := bw_eq Fam hFam N1 θ1 x y p1x p1y
  have hΓ2 := bw_le Fam hFam N2 θ2 x y p2x p2y v hv0
  set A1 := bv_K u1 (θ1 x)
  set A2 := bv_K v (θ2 x)
  set C1 := bv_K u1 (θ1 y)
  set C2 := bv_K v (θ2 y)
  have hA1 : 0 ≤ A1 := bv_K_nonneg _ _ hu0 p1x
  have hA2 : 0 ≤ A2 := bv_K_nonneg _ _ hv0 p2x
  have hC1 : 0 ≤ C1 := bv_K_nonneg _ _ hu0 p1y
  have hC2 : 0 ≤ C2 := bv_K_nonneg _ _ hv0 p2y
  rw [hΓ1, ← ENNReal.ofReal_add (by positivity)
    (by
      have := hA1.trans (hBx _ hu1' _ h1x)
      have hL0 : (0:ℝ) ≤ L := (Nat.cast_nonneg _).trans hLx
      positivity)]
  refine hΓ2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hA1B : A1 ≤ B := hBx _ hu1' _ h1x
  have hC1B : C1 ≤ B := hBy _ hu1' _ h1y
  have hA : A2 ≤ A1 + η := by
    have := hcx v hv' (θ2 x) h2x u1 hu1' (θ1 x) h1x hvd (by rwa [abs_sub_comm])
    linarith [le_abs_self (A2 - A1)]
  have hC : C2 ≤ C1 + η := by
    have := hcy v hv' (θ2 y) h2y u1 hu1' (θ1 y) h1y hvd (by rwa [abs_sub_comm])
    linarith [le_abs_self (C2 - C1)]
  have hN2x : (0:ℝ) ≤ N2 x := Nat.cast_nonneg _
  have hN2y : (0:ℝ) ≤ N2 y := Nat.cast_nonneg _
  have hN1x : (0:ℝ) ≤ N1 x := Nat.cast_nonneg _
  have hN1y : (0:ℝ) ≤ N1 y := Nat.cast_nonneg _
  have ex : (N2 x : ℝ) * A2 ≤ N1 x * A1 + L * η + K * (B + η) := by
    calc (N2 x : ℝ) * A2 ≤ (N1 x + K) * (A1 + η) :=
          mul_le_mul hKx hA hA2 (by positivity)
      _ = N1 x * A1 + N1 x * η + K * (A1 + η) := by ring
      _ ≤ N1 x * A1 + L * η + K * (B + η) := by
          gcongr
  have ey : (N2 y : ℝ) * C2 ≤ N1 y * C1 + L * η + K * (B + η) := by
    calc (N2 y : ℝ) * C2 ≤ (N1 y + K) * (C1 + η) :=
          mul_le_mul hKy hC hC2 (by positivity)
      _ = N1 y * C1 + N1 y * η + K * (C1 + η) := by ring
      _ ≤ N1 y * C1 + L * η + K * (B + η) := by
          gcongr
  linarith


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1) (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by
  intro ε' hε'
  set r := min (min μx μy) (min (1 - μx) (1 - μy)) / 2 with hr
  have hm : 0 < min (min μx μy) (min (1 - μx) (1 - μy)) :=
    lt_min (lt_min hμx.1 hμy.1) (lt_min (by linarith [hμx.2]) (by linarith [hμy.2]))
  have hm1 : min (min μx μy) (min (1 - μx) (1 - μy)) ≤ min μx μy := min_le_left _ _
  have hm2 : min (min μx μy) (min (1 - μx) (1 - μy)) ≤ 1 - μx :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min (min μx μy) (min (1 - μx) (1 - μy)) ≤ 1 - μy :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrpos : 0 < r := by rw [hr]; linarith
  have hrx : r ≤ μx / 2 := by rw [hr]; linarith [min_le_left μx μy]
  have hry : r ≤ μy / 2 := by rw [hr]; linarith [min_le_right μx μy]
  have hrx' : r ≤ (1 - μx) / 2 := by rw [hr]; linarith
  have hry' : r ≤ (1 - μy) / 2 := by rw [hr]; linarith
  set lo := min μx μy - r with hlo
  set hi := max μx μy + r with hhi
  have hlo0 : 0 < lo := by rw [hlo]; linarith [min_le_left μx μy, min_le_right μx μy, hm1]
  have hhi1 : hi < 1 := by
    rw [hhi]; rcases le_total μx μy with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hcx0 : 0 < μx - r := by linarith [hμx.1]
  have hcy0 : 0 < μy - r := by linarith [hμy.1]
  have hlx : Icc (μx - r) (μx + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by rw [hlo]; linarith [hv.1, min_le_left μx μy],
     by rw [hhi]; linarith [hv.2, le_max_left μx μy]⟩
  have hly : Icc (μy - r) (μy + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by rw [hlo]; linarith [hv.1, min_le_right μx μy],
     by rw [hhi]; linarith [hv.2, le_max_right μx μy]⟩
  obtain ⟨⟨Bx, hBx⟩, hux⟩ := bw_box lo hi (μx - r) (μx + r) hlo0 hhi1 hcx0 (by linarith)
  obtain ⟨⟨By, hBy⟩, huy⟩ := bw_box lo hi (μy - r) (μy + r) hlo0 hhi1 hcy0 (by linarith)
  set η := ε' / 8 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δx, hδx, hcx⟩ := hux η hη
  obtain ⟨δy, hδy, hcy⟩ := huy η hη
  set δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  set B := max (max Bx By) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μx - r) (μx + r), bv_K v s ≤ B :=
    fun v hv s hs => (hBx v hv s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μy - r) (μy + r), bv_K v s ≤ B :=
    fun v hv s hs => (hBy v hv s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μx - r) (μx + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μx - r) (μx + r), |v - v'| < δ → |s - s'| < δ →
        |bv_K v s - bv_K v' s'| < η :=
    fun v hv s hs v' hv' s' hs' h1 h2 => hcx v hv s hs v' hv' s' hs'
      (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
  have hcy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μy - r) (μy + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μy - r) (μy + r), |v - v'| < δ → |s - s'| < δ →
        |bv_K v s - bv_K v' s'| < η :=
    fun v hv s hs v' hv' s' hs' h1 h2 => hcy v hv s hs v' hv' s' hs'
      (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
  set ε := min (1 / 2 : ℝ) (ε' / (8 * (B + η + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεB : ε * (B + η) ≤ ε' / 8 := by
    have h1 : ε ≤ ε' / (8 * (B + η + 1)) := min_le_right _ _
    have h2 : ε * (8 * (B + η + 1)) ≤ ε' := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  refine ⟨ε, hε, ?_⟩
  have evx : ∀ᶠ m in atTop, θ m x ∈ Icc (μx - r) (μx + r) ∧ |θ m x - μx| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m x ∈ Icc (μx - r) (μx + r) :=
      hθx (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := (Metric.tendsto_nhds.1 hθx) (δ / 2) (by positivity)
    filter_upwards [h1, h2] with m h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  have evy : ∀ᶠ m in atTop, θ m y ∈ Icc (μy - r) (μy + r) ∧ |θ m y - μy| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m y ∈ Icc (μy - r) (μy + r) :=
      hθy (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := (Metric.tendsto_nhds.1 hθy) (δ / 2) (by positivity)
    filter_upwards [h1, h2] with m h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (evx.and evy)
  filter_upwards [eventually_ge_atTop (2 * n0)] with n hn
  intro t ht1 ht2
  have htn0 : n0 ≤ t := by
    have h1 : (2 * n0 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (n : ℝ) / 2 ≤ t := by nlinarith
    have h3 : (n0 : ℝ) ≤ t := by push_cast at h1; linarith
    exact_mod_cast h3
  obtain ⟨⟨hnx, hnx'⟩, ⟨hny, hny'⟩⟩ := hn0 n (by omega)
  obtain ⟨⟨htx, htx'⟩, ⟨hty, hty'⟩⟩ := hn0 t htn0
  have dx : |θ t x - θ n x| < δ := by
    rw [abs_lt] at hnx' htx' ⊢; constructor <;> linarith
  have dy : |θ t y - θ n y| < δ := by
    rw [abs_lt] at hny' hty' ⊢; constructor <;> linarith
  have dx' : |θ n x - θ t x| < δ := by rwa [abs_sub_comm]
  have dy' : |θ n y - θ t y| < δ := by rwa [abs_sub_comm]
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have htnR : (t : ℝ) ≤ n := by exact_mod_cast ht2
  have hcnt : ∀ z, (sampleCount xs n z : ℝ) ≤ sampleCount xs t z + ((n : ℝ) - t) := by
    intro z
    have := sampleCount_le_add xs z t n ht2
    have h' : ((sampleCount xs n z : ℕ) : ℝ) ≤ ((sampleCount xs t z + (n - t) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_sub ht2] at h'
    exact h'
  have hcnt' : ∀ z, (sampleCount xs t z : ℝ) ≤ sampleCount xs n z + 0 := by
    intro z; rw [add_zero]; exact_mod_cast sampleCount_mono' xs z ht2
  have hLt : ∀ z, (sampleCount xs t z : ℝ) ≤ n := fun z =>
    (by exact_mod_cast sampleCount_le_self xs z t : (sampleCount xs t z : ℝ) ≤ t).trans htnR
  have hLn : ∀ z, (sampleCount xs n z : ℝ) ≤ n := fun z => by
    exact_mod_cast sampleCount_le_self xs z n
  constructor
  · have := bw_compare Fam hFam x y lo hi _ _ _ _ hlo0 hhi1 hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs t) (sampleCount xs n) (θ t) (θ n)
      htx hty hnx hny dx dy ((n : ℝ) - t) n (by linarith) (hcnt x) (hcnt y) (hLt x) (hLt y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    have hk : (n : ℝ) - t ≤ ε * n := by linarith
    have : ((n : ℝ) - t) * (B + η) ≤ ε * n * (B + η) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have : ε * n * (B + η) ≤ ε' / 8 * n := by nlinarith
    rw [hηdef]; nlinarith
  · have := bw_compare Fam hFam x y lo hi _ _ _ _ hlo0 hhi1 hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs n) (sampleCount xs t) (θ n) (θ t)
      hnx hny htx hty dx' dy' 0 n le_rfl (hcnt' x) (hcnt' y) (hLn x) (hLn y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    have h0 : 2 * (n : ℝ) * η + 2 * 0 * (B + η) = (ε' * n) / 4 := by rw [hηdef]; ring
    rw [h0]
    have := mul_nonneg hε'.le hnR
    linarith



