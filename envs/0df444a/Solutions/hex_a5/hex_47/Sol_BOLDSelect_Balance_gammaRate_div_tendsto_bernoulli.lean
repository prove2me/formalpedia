-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_div_tendsto_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:40:27.23124+00:00
-- url     : https://prove2.me/submissions/d59ba2b2-51a6-4c20-a85d-df67dfc01129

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



noncomputable def dz_U (a b p q : ℝ) : ℝ :=
  1 / (1 + Real.exp (-((a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q))) /
    (a + b))))

lemma dz_U_logit (a b p q : ℝ) :
    (0 < dz_U a b p q ∧ dz_U a b p q < 1) ∧
      berL (dz_U a b p q) = (a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q))) /
        (a + b) := by
  obtain ⟨h01, hl⟩ := bv_logit _ (dz_U a b p q) (by unfold dz_U; rw [one_div])
  refine ⟨h01, ?_⟩
  unfold berL; rw [← hl, Real.log_div h01.1.ne' (by linarith [h01.2])]

lemma dz_U_mem (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) : dz_U a b p q ∈ uIcc p q := by
  obtain ⟨hU01, hLU⟩ := dz_U_logit a b p q
  set W := (a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q))) / (a + b) with hW
  have key : (a + b) * W = a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q)) := by
    rw [hW]; field_simp
  have hmU : dz_U a b p q ∈ Ioo (0 : ℝ) 1 := ⟨hU01.1, hU01.2⟩
  have hmp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2⟩
  have hmq : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2⟩
  have ep : berL p = Real.log p - Real.log (1 - p) := rfl
  have eq' : berL q = Real.log q - Real.log (1 - q) := rfl
  rcases le_total p q with h | h
  · have hl : berL p ≤ berL q := berL_strictMonoOn.monotoneOn hmp hmq h
    rw [uIcc_of_le h]
    constructor
    · apply (berL_strictMonoOn.le_iff_le hmp hmU).1
      rw [hLU]; rw [ep, eq'] at hl; rw [ep]; nlinarith
    · apply (berL_strictMonoOn.le_iff_le hmU hmq).1
      rw [hLU]; rw [ep, eq'] at hl; rw [eq']; nlinarith
  · have hl : berL q ≤ berL p := berL_strictMonoOn.monotoneOn hmq hmp h
    rw [uIcc_of_ge h]
    constructor
    · apply (berL_strictMonoOn.le_iff_le hmq hmU).1
      rw [hLU]; rw [ep, eq'] at hl; rw [eq']; nlinarith
    · apply (berL_strictMonoOn.le_iff_le hmU hmp).1
      rw [hLU]; rw [ep, eq'] at hl; rw [ep]; nlinarith

/-- real-weight minimisation identity for the Bernoulli divergence. -/
lemma dz_ident (a b p q v : ℝ) (hab : 0 < a + b) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hv : 0 < v ∧ v < 1) :
    a * bv_K v p + b * bv_K v q =
      (a + b) * bv_K v (dz_U a b p q) + (a * bv_K (dz_U a b p q) p + b * bv_K (dz_U a b p q) q) := by
  obtain ⟨hU01, hLU⟩ := dz_U_logit a b p q
  set U := dz_U a b p q
  set W := (a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q))) / (a + b) with hW
  have key : (a + b) * W = a * (Real.log p - Real.log (1 - p)) + b * (Real.log q - Real.log (1 - q)) := by
    rw [hW]; field_simp
  have hlogit : Real.log U - Real.log (1 - U) = W := hLU
  have hU1 : 0 < 1 - U := by linarith [hU01.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  unfold bv_K
  rw [Real.log_div hv.1.ne' hU01.1.ne', Real.log_div hv1.ne' hU1.ne',
    Real.log_div hU01.1.ne' hp.1.ne', Real.log_div hU1.ne' hp1.ne',
    Real.log_div hU01.1.ne' hq.1.ne', Real.log_div hU1.ne' hq1.ne',
    Real.log_div hv.1.ne' hp.1.ne', Real.log_div hv1.ne' hp1.ne',
    Real.log_div hv.1.ne' hq.1.ne', Real.log_div hv1.ne' hq1.ne']
  linear_combination (v - U) * (a + b) * hlogit + (v - U) * key

lemma dz_K_tendsto {f g : ℕ → ℝ} {v θ : ℝ} (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1)
    (hf : Tendsto f atTop (𝓝 v)) (hg : Tendsto g atTop (𝓝 θ)) :
    Tendsto (fun n => bv_K (f n) (g n)) atTop (𝓝 (bv_K v θ)) := by
  unfold bv_K
  have h1 : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
  have h2 : (1 : ℝ) - θ ≠ 0 := by linarith [hθ.2]
  have hf' : Tendsto (fun n => 1 - f n) atTop (𝓝 (1 - v)) := tendsto_const_nhds.sub hf
  have hg' : Tendsto (fun n => 1 - g n) atTop (𝓝 (1 - θ)) := tendsto_const_nhds.sub hg
  exact (hf.mul ((hf.div hg hθ.1.ne').log (div_ne_zero hv.1.ne' hθ.1.ne'))).add
    (hf'.mul ((hf'.div hg' h2).log (div_ne_zero h1 h2)))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (xstar x : Fin M) (μs μx αs αx : ℝ)
    (hμx : 0 < μx) (hlt : μx < μs) (hμs : μs < 1) (hαs : 0 < αs) (hαx : 0 < αx)
    (hNs : Tendsto (fun n => (N n xstar : ℝ) / n) atTop (𝓝 αs))
    (hNx : Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 αx))
    (hθs : Tendsto (fun n => θ n xstar) atTop (𝓝 μs))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
        ENNReal.ofReal αx * rateE Fam x v μx)) := by
  have hps : 0 < μs ∧ μs < 1 := ⟨hμx.trans hlt, hμs⟩
  have hpx : 0 < μx ∧ μx < 1 := ⟨hμx, hlt.trans hμs⟩
  have hαsx : 0 < αs + αx := by linarith
  set U : ℝ := dz_U αs αx μs μx with hU
  set V : ℝ := αs * bv_K U μs + αx * bv_K U μx with hV
  have hU01 := (dz_U_logit αs αx μs μx).1
  have hUmem : U ∈ Icc μx μs := by
    have := dz_U_mem αs αx μs μx hαs.le hαx.le hαsx hps hpx
    rwa [uIcc_of_ge hlt.le] at this
  have hval : ∀ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
      ENNReal.ofReal αx * rateE Fam x v μx =
        ENNReal.ofReal (αs * bv_K v μs + αx * bv_K v μx) := by
    intro v hv
    have hv01 : 0 < v ∧ v < 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have k1 : 0 ≤ bv_K v μs := bv_K_nonneg _ _ hv01 hps
    have k2 : 0 ≤ bv_K v μx := bv_K_nonneg _ _ hv01 hpx
    have r1 : rateE Fam xstar v μs = ENNReal.ofReal (bv_K v μs) := bv_rate Fam hFam xstar v μs hv01 hps
    have r2 : rateE Fam x v μx = ENNReal.ofReal (bv_K v μx) := bv_rate Fam hFam x v μx hv01 hpx
    rw [r1, r2, ← ENNReal.ofReal_mul hαs.le, ← ENNReal.ofReal_mul hαx.le,
      ← ENNReal.ofReal_add (mul_nonneg hαs.le k1) (mul_nonneg hαx.le k2)]
  have hinf : (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
      ENNReal.ofReal αx * rateE Fam x v μx) = ENNReal.ofReal V := by
    apply le_antisymm
    · exact (iInf₂_le U hUmem).trans (le_of_eq (hval U hUmem))
    · refine le_iInf₂ (fun v hv => ?_)
      rw [hval v hv]
      apply ENNReal.ofReal_le_ofReal
      have hv01 : 0 < v ∧ v < 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [dz_ident αs αx μs μx v hαsx hps hpx hv01]
      have : 0 ≤ bv_K v U := bv_K_nonneg v U hv01 hU01
      have : 0 ≤ (αs + αx) * bv_K v U := mul_nonneg hαsx.le this
      linarith
  rw [hinf]
  set a : ℕ → ℝ := fun n => (N n xstar : ℝ) / n with ha
  set b : ℕ → ℝ := fun n => (N n x : ℝ) / n with hb
  set F : ℕ → ℝ := fun n => a n * bv_K (dz_U (a n) (b n) (θ n xstar) (θ n x)) (θ n xstar) +
    b n * bv_K (dz_U (a n) (b n) (θ n xstar) (θ n x)) (θ n x) with hF
  have ev1 : ∀ᶠ n in atTop, θ n xstar ∈ Ioo (0 : ℝ) 1 := hθs.eventually (Ioo_mem_nhds hps.1 hps.2)
  have ev2 : ∀ᶠ n in atTop, θ n x ∈ Ioo (0 : ℝ) 1 := hθx.eventually (Ioo_mem_nhds hpx.1 hpx.2)
  have ev3 : ∀ᶠ n in atTop, 0 < a n := hNs.eventually (lt_mem_nhds hαs)
  have ev4 : ∀ᶠ n in atTop, 0 < b n := hNx.eventually (lt_mem_nhds hαx)
  have heq : ∀ᶠ n in atTop, ENNReal.ofReal (F n) = gammaRate Fam (N n) (θ n) xstar x / n := by
    filter_upwards [ev1, ev2, ev3, ev4, eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : ∀ z, 0 < (N n z : ℝ) / n → 0 < N n z := by
      intro z h
      by_contra hc; push_neg at hc
      have : N n z = 0 := by omega
      simp only [this, Nat.cast_zero, zero_div, lt_irrefl] at h
    have hNs0 := hpos xstar h3
    have hNx0 := hpos x h4
    have hg := gammaRate_bernoulli Fam hFam (N n) (θ n) xstar x hNs0 hNx0 ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩
    dsimp only at hg
    rw [hg, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hnR]
    congr 1
    have hS0 : (0 : ℝ) < (N n xstar : ℝ) + N n x := by
      have : (0:ℝ) < N n xstar := by exact_mod_cast hNs0
      have : (0:ℝ) ≤ N n x := Nat.cast_nonneg _
      linarith
    have hUe : dz_U (a n) (b n) (θ n xstar) (θ n x) = 1 / (1 + Real.exp (-(((N n xstar : ℝ) *
        (Real.log (θ n xstar) - Real.log (1 - θ n xstar)) + (N n x : ℝ) *
        (Real.log (θ n x) - Real.log (1 - θ n x))) / ((N n xstar : ℝ) + (N n x : ℝ))))) := by
      unfold dz_U
      congr 4
      rw [ha, hb]; dsimp only
      field_simp
    rw [hF]; dsimp only; rw [hUe]
    unfold bv_K
    rw [ha, hb]; dsimp only
    field_simp
  refine Tendsto.congr' heq (ENNReal.tendsto_ofReal ?_)
  have hab : Tendsto (fun n => a n + b n) atTop (𝓝 (αs + αx)) := hNs.add hNx
  have hls : Tendsto (fun n => Real.log (θ n xstar) - Real.log (1 - θ n xstar)) atTop
      (𝓝 (Real.log μs - Real.log (1 - μs))) :=
    (hθs.log hps.1.ne').sub ((tendsto_const_nhds.sub hθs).log (by linarith [hps.2]))
  have hlx : Tendsto (fun n => Real.log (θ n x) - Real.log (1 - θ n x)) atTop
      (𝓝 (Real.log μx - Real.log (1 - μx))) :=
    (hθx.log hpx.1.ne').sub ((tendsto_const_nhds.sub hθx).log (by linarith [hpx.2]))
  have hw := ((hNs.mul hls).add (hNx.mul hlx)).div hab hαsx.ne'
  have hden : (1 : ℝ) + Real.exp (-((αs * (Real.log μs - Real.log (1 - μs)) +
      αx * (Real.log μx - Real.log (1 - μx))) / (αs + αx))) ≠ 0 := by positivity
  have hUt : Tendsto (fun n => dz_U (a n) (b n) (θ n xstar) (θ n x)) atTop (𝓝 U) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hw.neg.rexp) hden
  exact (hNs.mul (dz_K_tendsto hU01 hps hUt hθs)).add (hNx.mul (dz_K_tendsto hU01 hpx hUt hθx))


