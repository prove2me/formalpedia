-- Prove2me | solution 1 for BOLDSelect.Balance.bold_bernoulli_never_resamples_zero_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:13:56.107138+00:00
-- url     : https://prove2.me/submissions/2240579e-828a-4264-a467-3a96152a2e8f

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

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

lemma ber_top_c0 (u : ℝ) (hu : 0 < u) :
    (⨆ l : ℝ, ((l * u - Real.log (1 - 0 + 0 * Real.exp l) : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / u))
  refine EReal.coe_lt_coe_iff.mpr ?_
  simp only [sub_zero, zero_mul, add_zero, Real.log_one]
  rw [div_mul_cancel₀ _ hu.ne']
  have := le_abs_self y; linarith


lemma bz_rateE_top {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (u : ℝ) (hu : 0 < u) :
    rateE Fam x u 0 = ⊤ := by
  have h0 : berC 0 = 0 := by unfold berC; simp
  unfold rateE
  rw [ber_rateI Fam hFam, h0, ber_top_c0 u hu]
  rfl

lemma bz_rateE_zero {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) :
    rateE Fam x 0 0 = 0 := by
  have h0 : berC 0 = 0 := by unfold berC; simp
  unfold rateE
  rw [ber_rateI Fam hFam, h0]
  simp

lemma bz_rateE_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ)) (x : Fin M) (t : ℝ) (ht : 0 < t ∧ t < 1) :
    rateE Fam x 0 t ≠ 0 := by
  have hc : berC t = t := by
    unfold berC; rw [min_eq_right ht.2.le]; exact max_eq_right ht.1.le
  have he : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hz : 0 < 1 - t + t * Real.exp (-1) := ber_Z_pos t (-1) ⟨ht.1.le, ht.2.le⟩
  have hlt : 1 - t + t * Real.exp (-1) < 1 := by nlinarith
  have hpos : 0 < -Real.log (1 - t + t * Real.exp (-1)) := by
    have := Real.log_neg hz hlt; linarith
  have hle : (((-Real.log (1 - t + t * Real.exp (-1)) : ℝ)) : EReal) ≤ rateI Fam x 0 t := by
    rw [ber_rateI Fam hFam, hc]
    refine le_trans (le_of_eq ?_) (le_iSup _ (-1 : ℝ))
    congr 1; ring
  unfold rateE
  intro h0
  rw [EReal.toENNReal_eq_zero_iff] at h0
  have := hle.trans h0
  have : (-Real.log (1 - t + t * Real.exp (-1)) : ℝ) ≤ 0 := by exact_mod_cast this
  linarith

lemma bz_root_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b z : Fin M) (hb : 0 < θ b) (hz : θ z = 0) : 0 ≤ root Fam N θ b z := by
  classical
  unfold root
  split_ifs with h
  · have hm' : h.choose ∈ uIcc (θ b) (θ z) := h.choose_spec.1
    generalize h.choose = r at hm' ⊢
    rw [hz, uIcc_of_ge hb.le] at hm'
    exact hm'.1
  · exact hb.le

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b z y : Fin M) (hargmax : argmaxSet θ = {b})
    (hθb : 0 < θ b ∧ θ b < 1) (hzb : z ≠ b) (hθz : θ z = 0) (hNz : 0 < N z)
    (hyb : y ≠ b) (hy : gammaRate Fam N θ b y ≠ ⊤) (c : Fin M) (hc : BOLDChoice Fam N θ c) :
    c ≠ z := by
  have hF : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - berC θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (berC θ) • Measure.dirac (1 : ℝ) := hFam
  intro hcz
  subst hcz
  obtain ⟨h1, h2⟩ := hc.2 b hargmax
  by_cases hΔ : 1 < balanceSum Fam N θ b
  · exact hzb (h1 hΔ)
  obtain ⟨-, hmin⟩ := h2 hΔ
  have hfin : gammaRate Fam N θ b c ≠ ⊤ := ne_top_of_le_ne_top hy (hmin y hyb)
  have hr := bz_root_nonneg Fam N θ b c hθb.1 hθz
  rcases hr.lt_or_eq with hr | hr
  · apply hfin
    unfold gammaRate
    rw [hθz, bz_rateE_top Fam hF c _ hr, ENNReal.mul_top (by exact_mod_cast hNz.ne')]
    exact add_top _
  · apply hΔ
    have hterm : rateE Fam b (root Fam N θ b c) (θ b) / rateE Fam c (root Fam N θ b c) (θ c) = ⊤ := by
      rw [← hr, hθz, bz_rateE_zero Fam hF c]
      exact ENNReal.div_zero (bz_rateE_pos Fam hF b (θ b) hθb)
    have hle : rateE Fam b (root Fam N θ b c) (θ b) / rateE Fam c (root Fam N θ b c) (θ c) ≤
        balanceSum Fam N θ b := by
      unfold balanceSum
      exact Finset.single_le_sum
        (f := fun x => rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x))
        (fun _ _ => bot_le) (Finset.mem_erase.2 ⟨hzb, Finset.mem_univ _⟩)
    rw [hterm, top_le_iff] at hle
    rw [hle]; exact ENNReal.one_lt_top
