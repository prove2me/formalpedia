-- Prove2me | solution 1 for IncentInfoAcq.theorem_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:13.044102+00:00
-- url     : https://prove2.me/submissions/2b927d42-fe04-4e67-9107-3f47705ceabe

import Mathlib
import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace DP

/-- Standard Gaussian density. -/
noncomputable def gphi (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- `G(z) = 2Φ(z) − 1` for the Gaussian. -/
noncomputable def Gc (z : ℝ) : ℝ := 2 * cdf gphi z - 1

/-- The counterexample cost: `c(λ) = max(0, G(√λ) − 1/(1 + λ^{1/4}))`. -/
noncomputable def ccost (lam : ℝ) : ℝ :=
  max 0 (Gc (Real.sqrt lam) - 1 / (1 + Real.sqrt (Real.sqrt lam)))

/-! ## Helpers (fork DA) -/

lemma DA_gphi_eq (x : ℝ) : gphi x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  simp [gphi, ProbabilityTheory.gaussianPDFReal]

lemma DA_gphi_hasDerivAt (x : ℝ) : HasDerivAt gphi (-x * gphi x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by push_cast; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr_deriv ?_
  simp only [gphi]; ring

lemma DA_gphi_deriv (x : ℝ) : deriv gphi x = -x * gphi x := (DA_gphi_hasDerivAt x).deriv

lemma DA_cdf_deriv {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma DA_cdf_sub {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (a b : ℝ) :
    cdf ϕ b - cdf ϕ a = ∫ y in a..b, ϕ y :=
  intervalIntegral.integral_Iic_sub_Iic hϕ.2.2.1.integrableOn hϕ.2.2.1.integrableOn

lemma DA_cdf_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) :
    cdf ϕ (-z) = 1 - cdf ϕ z := by
  obtain ⟨_, _, hi, hmass, he, _⟩ := hϕ
  have hr := integral_comp_neg_Ioi z ϕ
  simp only [he] at hr
  unfold cdf
  rw [← hr]
  have := intervalIntegral.integral_Iic_add_Ioi (b := z) hi.integrableOn hi.integrableOn
  linarith

lemma DA_cdf_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : cdf ϕ 0 = 1 / 2 := by
  have := DA_cdf_neg hϕ 0
  simp only [neg_zero] at this
  linarith

lemma DA_cdf_mono {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Monotone (cdf ϕ) :=
  monotone_of_deriv_nonneg (fun x => (DA_cdf_deriv hϕ x).differentiableAt)
    (fun x => by rw [(DA_cdf_deriv hϕ x).deriv]; exact hϕ.2.1 x)

lemma DA_cdf_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : 0 ≤ cdf ϕ z :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => hϕ.2.1 x)

lemma DA_cdf_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : cdf ϕ z ≤ 1 := by
  have h1 := DA_cdf_neg hϕ z
  have h2 := DA_cdf_nonneg hϕ (-z)
  linarith

/-! ## Gaussian facts (fork DA) -/

lemma gphi_signal : IsSignalDensity gphi := by
  have heq : gphi = ProbabilityTheory.gaussianPDFReal 0 1 := funext DA_gphi_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gphi; fun_prop
  · intro x; rw [DA_gphi_eq]; exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  · rw [heq]; exact ProbabilityTheory.integrable_gaussianPDFReal _ _
  · rw [heq]; exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero
  · intro x; simp [gphi]
  · intro x hx y hy hxy
    simp only [gphi]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.2
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    linarith

lemma gphi_pos (x : ℝ) : 0 < gphi x := by
  unfold gphi
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma gphi_zero_le : gphi 0 ≤ 1 / 2 := by
  simp only [gphi]
  norm_num
  rw [← mul_inv, ← Real.sqrt_mul Real.pi_pos.le]
  rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) (by norm_num)]
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have := Real.pi_gt_three
  norm_num; linarith

lemma DA_eta (x : ℝ) : eta gphi x = ((x ^ 2 : ℝ) : EReal) := by
  have hne : gphi x ≠ 0 := (gphi_pos x).ne'
  simp only [eta, hne, if_false, etaReal, DA_gphi_deriv]
  congr 1
  field_simp

lemma gphi_IEA : IncreasingElasticityAbove gphi 1 := by
  intro x hx y hy hxy
  simp only [DA_eta]
  have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_of_lt hx) hxy 2
  exact max_le_max (EReal.coe_le_coe_iff.2 h) le_rfl

lemma Gc_le (z : ℝ) (hz : 0 ≤ z) : Gc z ≤ 2 * z * gphi 0 := by
  have h := DA_cdf_sub gphi_signal 0 z
  rw [DA_cdf_zero gphi_signal] at h
  have hle : (∫ y in (0:ℝ)..z, gphi y) ≤ ∫ y in (0:ℝ)..z, gphi 0 := by
    apply intervalIntegral.integral_mono_on hz
    · exact gphi_signal.1.continuous.intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro x hx
      exact gphi_signal.2.2.2.2.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx.1) hx.1
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  unfold Gc
  linarith

lemma Gc_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ Gc z := by
  have := DA_cdf_mono gphi_signal hz
  rw [DA_cdf_zero gphi_signal] at this
  unfold Gc; linarith

lemma Gc_le_one (z : ℝ) : Gc z ≤ 1 := by
  have := DA_cdf_le_one gphi_signal z
  unfold Gc; linarith

lemma Gc_mono : Monotone Gc := by
  intro a b hab
  have := DA_cdf_mono gphi_signal hab
  unfold Gc; linarith

lemma Gc_cont : Continuous Gc := by
  have : Continuous (cdf gphi) :=
    continuous_iff_continuousAt.2 fun x => (DA_cdf_deriv gphi_signal x).continuousAt
  unfold Gc
  fun_prop

lemma DA_cdf_tendsto : Tendsto (cdf gphi) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := gphi) (s := fun n : ℝ => Iic n)
    (fun _ => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    gphi_signal.2.2.1.integrableOn
  have hU : (⋃ n : ℝ, Iic n) = univ := iUnion_Iic
  rw [hU, Measure.restrict_univ, gphi_signal.2.2.2.1] at h
  exact h

lemma Gc_tendsto : Tendsto Gc atTop (𝓝 1) := by
  have := (DA_cdf_tendsto.const_mul 2).sub_const 1
  norm_num at this
  exact this

lemma Gc_one_pos : 0 < Gc 1 := by
  have h := DA_cdf_sub gphi_signal 0 1
  rw [DA_cdf_zero gphi_signal] at h
  have hp : 0 < ∫ y in (0:ℝ)..1, gphi y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (gphi_signal.1.continuous.intervalIntegrable _ _) (fun x _ => gphi_pos x) one_pos
  unfold Gc; linarith

/-! ## The cost (fork DA) -/

lemma DA_den_pos (lam : ℝ) : 0 < 1 + Real.sqrt (Real.sqrt lam) := by
  have := Real.sqrt_nonneg (Real.sqrt lam); linarith

lemma ccost_cont : Continuous ccost := by
  unfold ccost
  have h1 : Continuous fun lam : ℝ => Gc (Real.sqrt lam) := Gc_cont.comp Real.continuous_sqrt
  have h2 : Continuous fun lam : ℝ => 1 / (1 + Real.sqrt (Real.sqrt lam)) :=
    continuous_const.div (by fun_prop) (fun lam => (DA_den_pos lam).ne')
  exact continuous_const.max (h1.sub h2)

lemma ccost_nonneg (lam : ℝ) : 0 ≤ ccost lam := le_max_left _ _

lemma ccost_small : ccost (1 / 16) = 0 := by
  have hs1 : Real.sqrt (1 / 16) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold ccost
  rw [hs1, hs2]
  have h1 := Gc_le (1 / 4) (by norm_num)
  have h2 := gphi_zero_le
  have h3 : gphi 0 ≥ 0 := (gphi_pos 0).le
  apply max_eq_left
  nlinarith

/-- `1 − c(λ) → 0`: for every `δ > 0`, eventually `1 − c(λ) < δ`, and eventually `c > 0`. -/
lemma ccost_gap (δ : ℝ) (hδ : 0 < δ) : ∃ L, ∀ lam, L < lam → 1 - ccost lam < δ ∧ 0 < ccost lam := by
  have hA : Tendsto (fun lam : ℝ => Gc (Real.sqrt lam)) atTop (𝓝 1) :=
    Gc_tendsto.comp Real.tendsto_sqrt_atTop
  have hB : Tendsto (fun lam : ℝ => 1 / (1 + Real.sqrt (Real.sqrt lam))) atTop (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => 1 + Real.sqrt (Real.sqrt lam)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1
        (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    have h := this.inv_tendsto_atTop
    refine h.congr (fun lam => ?_)
    simp [one_div]
  have hC := hA.sub hB
  rw [sub_zero] at hC
  have hev : ∀ᶠ lam in atTop,
      Gc (Real.sqrt lam) - 1 / (1 + Real.sqrt (Real.sqrt lam)) ∈ Ioo (max (1 - δ) (1 / 2)) 2 :=
    hC (Ioo_mem_nhds (max_lt (by linarith) (by norm_num)) (by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.1 hev
  refine ⟨L, fun lam hlam => ?_⟩
  have h := hL lam hlam.le
  have hm := (max_lt_iff.1 h.1)
  have hpos : 0 < Gc (Real.sqrt lam) - 1 / (1 + Real.sqrt (Real.sqrt lam)) := by linarith
  unfold ccost
  rw [max_eq_right hpos.le]
  exact ⟨by linarith, hpos⟩

end DP
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace DP

/-! ## Expected transfer analysis, general signal density (fork DB) -/

lemma DB_phi_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ |y| = ϕ y := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hϕ.2.2.2.2.1]

lemma DB_phi_le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {x y : ℝ} (h : |x| ≤ |y|) :
    ϕ y ≤ ϕ x := by
  rw [← DB_phi_abs hϕ x, ← DB_phi_abs hϕ y]
  exact hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h

lemma DB_payoff_eq (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) (b : ℝ) :
    reportPayoff ϕ lam t b = ∫ x, t (x - b) * (lam * ϕ (lam * x)) := by
  simp [reportPayoff, sigDens]

lemma DB_g_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : lam ≠ 0) :
    Integrable (fun x => lam * ϕ (lam * x)) :=
  (hϕ.2.2.1.comp_mul_left' hlam).const_mul lam

lemma DB_g_integral {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, lam * ϕ (lam * x) = 1 := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ϕ x) lam, hϕ.2.2.2.1, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

lemma DB_tg_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : lam ≠ 0) (b : ℝ) :
    Integrable (fun x => t (x - b) * (lam * ϕ (lam * x))) :=
  (DB_g_int hϕ hlam).bdd_mul (c := 1) ((ht.1.comp (measurable_id.sub_const b)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.2.1 (x - b)])

lemma DB_payoff_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℝ) : 0 ≤ reportPayoff ϕ lam t b := by
  rw [DB_payoff_eq]
  exact integral_nonneg fun x => mul_nonneg (ht.2.1 _).1 (mul_nonneg hlam (hϕ.2.1 _))

lemma DB_payoff_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ 1 := by
  rw [DB_payoff_eq, ← DB_g_integral hϕ hlam]
  refine integral_mono (DB_tg_int hϕ ht hlam.ne' b) (DB_g_int hϕ hlam.ne') fun x => ?_
  have h1 := mul_nonneg hlam.le (hϕ.2.1 (lam * x))
  have h2 := ht.2.1 (x - b)
  simp only
  nlinarith

lemma DB_bdd {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) : BddAbove (range fun b => reportPayoff ϕ lam t b) :=
  ⟨1, by rintro _ ⟨b, rfl⟩; exact DB_payoff_le_one hϕ ht hlam b⟩

lemma DB_payoff_le_E {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ E ϕ lam t := by
  unfold E
  rw [if_pos hlam]
  exact le_csSup (DB_bdd hϕ ht hlam) ⟨b, rfl⟩

lemma DB_E_le_of {ϕ : ℝ → ℝ} {t : ℝ → ℝ} {lam a : ℝ} (hlam : 0 < lam)
    (h : ∀ b, reportPayoff ϕ lam t b ≤ a) : E ϕ lam t ≤ a := by
  unfold E
  rw [if_pos hlam]
  exact csSup_le (range_nonempty _) (by rintro _ ⟨b, rfl⟩; exact h b)

lemma E_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) (lam : ℝ) :
    0 ≤ E ϕ lam t := by
  by_cases hlam : 0 < lam
  · exact (DB_payoff_nonneg hϕ ht hlam.le 0).trans (DB_payoff_le_E hϕ ht hlam 0)
  · unfold E; rw [if_neg hlam]

lemma E_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) (lam : ℝ) :
    E ϕ lam t ≤ 1 := by
  by_cases hlam : 0 < lam
  · exact DB_E_le_of hlam (DB_payoff_le_one hϕ ht hlam)
  · unfold E; rw [if_neg hlam]; norm_num

/-- The `L¹` distance between the scaled densities. -/
noncomputable def DB_D (ϕ : ℝ → ℝ) (lam mu : ℝ) : ℝ :=
  ∫ x, |lam * ϕ (lam * x) - mu * ϕ (mu * x)|

lemma DB_payoff_sub_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (b : ℝ) :
    reportPayoff ϕ lam t b ≤ reportPayoff ϕ mu t b + DB_D ϕ lam mu := by
  rw [DB_payoff_eq, DB_payoff_eq]
  have hsub : (∫ x, t (x - b) * (lam * ϕ (lam * x))) - ∫ x, t (x - b) * (mu * ϕ (mu * x)) =
      ∫ x, t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)) := by
    rw [← integral_sub (DB_tg_int hϕ ht hlam.ne' b) (DB_tg_int hϕ ht hmu.ne' b)]
    congr 1; ext x; ring
  have hint : Integrable (fun x => |lam * ϕ (lam * x) - mu * ϕ (mu * x)|) :=
    ((DB_g_int hϕ hlam.ne').sub (DB_g_int hϕ hmu.ne')).abs
  have := norm_integral_le_of_norm_le (f := fun x => t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)))
    hint (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := ht.2.1 (x - b)
      have h2 : |t (x - b)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) h2))
  rw [Real.norm_eq_abs] at this
  unfold DB_D
  linarith [le_abs_self (∫ x, t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)))]

lemma DB_D_symm (ϕ : ℝ → ℝ) (lam mu : ℝ) : DB_D ϕ lam mu = DB_D ϕ mu lam := by
  unfold DB_D; congr 1; ext x; exact abs_sub_comm _ _

lemma DB_E_dist {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    |E ϕ mu t - E ϕ lam t| ≤ DB_D ϕ lam mu := by
  have h1 : E ϕ lam t ≤ E ϕ mu t + DB_D ϕ lam mu :=
    DB_E_le_of hlam fun b => (DB_payoff_sub_le hϕ ht hlam hmu b).trans
      (by linarith [DB_payoff_le_E hϕ ht hmu b])
  have h2 : E ϕ mu t ≤ E ϕ lam t + DB_D ϕ lam mu := by
    rw [DB_D_symm]
    exact DB_E_le_of hmu fun b => (DB_payoff_sub_le hϕ ht hmu hlam b).trans
      (by linarith [DB_payoff_le_E hϕ ht hlam b])
  rw [abs_le]; constructor <;> linarith

lemma DB_D_tendsto {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun mu => DB_D ϕ lam mu) (𝓝 lam) (𝓝 0) := by
  have hc : Continuous ϕ := hϕ.1.continuous
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 lam)
    (F := fun mu x => |lam * ϕ (lam * x) - mu * ϕ (mu * x)|) (f := fun _ => (0:ℝ))
    (fun x => lam * ϕ (lam * x) + 2 * lam * ϕ (lam / 2 * x))
    (Eventually.of_forall fun mu => (by fun_prop : Continuous fun x =>
      |lam * ϕ (lam * x) - mu * ϕ (mu * x)|).aestronglyMeasurable)
    (by
      filter_upwards [Ioo_mem_nhds (by linarith : lam / 2 < lam) (by linarith : lam < 2 * lam)]
        with mu hmu
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have hmu0 : 0 < mu := by linarith [hmu.1]
      have a1 := mul_nonneg hlam.le (hϕ.2.1 (lam * x))
      have a2 := mul_nonneg hmu0.le (hϕ.2.1 (mu * x))
      have hph : ϕ (mu * x) ≤ ϕ (lam / 2 * x) := by
        apply DB_phi_le_of_abs_le hϕ
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < lam / 2), abs_of_pos hmu0]
        exact mul_le_mul_of_nonneg_right hmu.1.le (abs_nonneg x)
      have a3 : mu * ϕ (mu * x) ≤ 2 * lam * ϕ (lam / 2 * x) :=
        mul_le_mul (by linarith [hmu.2]) hph (hϕ.2.1 _) (by linarith)
      rw [abs_le]; constructor <;> linarith)
    ((DB_g_int hϕ hlam.ne').add (by
      have := (DB_g_int hϕ (by positivity : lam / 2 ≠ 0)).const_mul 4
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only; ring))
    (Eventually.of_forall fun x => by
      have : Continuous fun mu => |lam * ϕ (lam * x) - mu * ϕ (mu * x)| := by fun_prop
      simpa using this.tendsto lam)
  simpa [DB_D] using hlim

lemma E_contOn {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) :
    ContinuousOn (fun lam => E ϕ lam t) (Ioi 0) := by
  intro lam hlam
  have hlam' : 0 < lam := hlam
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (DB_D_tendsto hϕ hlam')
  filter_upwards [Ioi_mem_nhds hlam'] with mu hmu
  rw [Real.dist_eq]
  exact DB_E_dist hϕ ht hlam' hmu

lemma DB_payoff_small {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {ε R lam : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R) (hR : ∀ y, R < |y| → t y < ε) (hlam : 0 < lam)
    (b : ℝ) : reportPayoff ϕ lam t b ≤ ε + (2 * R) * (lam * ϕ 0) := by
  rw [DB_payoff_eq]
  have hind : Integrable ((Icc (b - R) (b + R)).indicator (fun _ => lam * ϕ 0)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (fun x => ε * (lam * ϕ (lam * x)) +
      (Icc (b - R) (b + R)).indicator (fun _ => lam * ϕ 0) x) :=
    ((DB_g_int hϕ hlam.ne').const_mul ε).add hind
  calc (∫ x, t (x - b) * (lam * ϕ (lam * x)))
      ≤ ∫ x, (ε * (lam * ϕ (lam * x)) + (Icc (b - R) (b + R)).indicator (fun _ => lam * ϕ 0) x) := by
        refine integral_mono (DB_tg_int hϕ ht hlam.ne' b) hint2 fun x => ?_
        have hg := mul_nonneg hlam.le (hϕ.2.1 (lam * x))
        have htx := ht.2.1 (x - b)
        simp only
        by_cases hx : x ∈ Icc (b - R) (b + R)
        · rw [indicator_of_mem hx]
          have hle : ϕ (lam * x) ≤ ϕ 0 := DB_phi_le_of_abs_le hϕ (by simp only [abs_zero]; exact abs_nonneg _)
          have h1 : lam * ϕ (lam * x) ≤ lam * ϕ 0 := mul_le_mul_of_nonneg_left hle hlam.le
          have h2 : t (x - b) * (lam * ϕ (lam * x)) ≤ lam * ϕ (lam * x) :=
            mul_le_of_le_one_left hg htx.2
          nlinarith
        · rw [indicator_of_notMem hx]
          have hxR : R < |x - b| := by
            simp only [mem_Icc, not_and_or, not_le] at hx
            rcases hx with hx | hx
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have := hR _ hxR
          nlinarith
    _ = ε + (2 * R) * (lam * ϕ 0) := by
        rw [integral_add ((DB_g_int hϕ hlam.ne').const_mul ε) hind, integral_const_mul,
          DB_g_integral hϕ hlam, integral_indicator_const _ measurableSet_Icc]
        simp only [measureReal_def, Real.volume_Icc, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by linarith)]
        ring

lemma E_tendsto_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) :
    Tendsto (fun lam => E ϕ lam t) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun lam => lt_of_lt_of_le ha (E_nonneg hϕ ht lam),
    fun a ha => ?_⟩
  have hev : ∀ᶠ y in cocompact ℝ, t y < a / 2 := ht.2.2.eventually (gt_mem_nhds (by linarith))
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨R1, hR1⟩, ⟨R2, hR2⟩⟩ := hev
  set R := max (max (-R1) R2) 0
  have hR : ∀ y, R < |y| → t y < a / 2 := by
    intro y hy
    have h1 : max (-R1) R2 < |y| := lt_of_le_of_lt (le_max_left _ _) hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h1
      exact hR2 y (by linarith [le_max_right (-R1) R2])
    · rw [abs_of_nonpos hy0] at h1
      exact hR1 y (by linarith [le_max_left (-R1) R2])
  have h0 : 0 ≤ ϕ 0 := hϕ.2.1 0
  set C := 2 * R * ϕ 0 + 1
  have hC : 0 < C := by have : 0 ≤ R := le_max_right _ _; positivity
  have hev2 : ∀ᶠ lam in 𝓝[>] (0:ℝ), lam < a / (2 * C) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev2, self_mem_nhdsWithin] with lam hl hpos
  have hpos' : 0 < lam := hpos
  have hb := DB_E_le_of hpos' (DB_payoff_small hϕ ht (by linarith) (le_max_right _ _) hR hpos')
  have : lam * C < a / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hl; nlinarith
  have hR' : 0 ≤ R := le_max_right _ _
  have : 2 * R * (lam * ϕ 0) ≤ lam * C := by
    have : 2 * R * (lam * ϕ 0) = lam * (2 * R * ϕ 0) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hpos'.le
  linarith

/-- If `ϕ > 0` everywhere and `E(λ₀; t) = 0` at one `λ₀ > 0`, then `E(·; t) ≡ 0`. -/
lemma E_zero_all {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (hpos : ∀ x, 0 < ϕ x) {t : ℝ → ℝ}
    (ht : IsAdmissible t) {lam0 : ℝ} (hl0 : 0 < lam0) (h0 : E ϕ lam0 t = 0) (lam : ℝ) :
    E ϕ lam t = 0 := by
  have hp0 : reportPayoff ϕ lam0 t 0 = 0 :=
    le_antisymm (h0 ▸ DB_payoff_le_E hϕ ht hl0 0) (DB_payoff_nonneg hϕ ht hl0.le 0)
  rw [DB_payoff_eq] at hp0
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (ht.2.1 _).1 (mul_nonneg hl0.le (hϕ.2.1 _)))
    (DB_tg_int hϕ ht hl0.ne' 0)).1 hp0
  have ht0 : t =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    simp only [sub_zero, Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.1 hx).resolve_right (mul_pos hl0 (hpos _)).ne'
  by_cases hlam : 0 < lam
  · have hpay : ∀ b, reportPayoff ϕ lam t b = 0 := by
      intro b
      rw [DB_payoff_eq]
      have hb : ∀ᵐ x ∂volume, t (x - b) = 0 := by
        have := (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp ht0
        filter_upwards [this] with x hx
        simpa using hx
      have : (fun x => t (x - b) * (lam * ϕ (lam * x))) =ᵐ[volume] 0 := by
        filter_upwards [hb] with x hx
        simp only [Pi.zero_apply]
        rw [hx, zero_mul]
      rw [integral_congr_ae this]
      simp
    unfold E
    rw [if_pos hlam]
    have : (range fun b => reportPayoff ϕ lam t b) = {0} := by
      ext y; simp [hpay]
    rw [this, csSup_singleton]
  · unfold E; rw [if_neg hlam]

/-- Abstract well-posedness: an upper semicontinuous objective on `[0, ∞)` which is eventually
strictly below its value at some point has a largest maximizer. -/
lemma wellPosedFor_of {F c : ℝ → ℝ}
    (husc : UpperSemicontinuousOn (fun lam => F lam - c lam) (Ici 0)) {lam0 L : ℝ} (h0 : 0 ≤ lam0)
    (hL : ∀ lam, L < lam → F lam - c lam < F lam0 - c lam0) : WellPosedFor F c := by
  set f := fun lam => F lam - c lam with hf
  set M := max L lam0
  have hK : IsCompact (Icc 0 M) := isCompact_Icc
  have hKne : (Icc 0 M).Nonempty := ⟨lam0, h0, le_max_right _ _⟩
  obtain ⟨p, hpK, hpmax⟩ := (husc.mono Icc_subset_Ici_self).exists_isMaxOn hKne hK
  have hglob : ∀ μ, 0 ≤ μ → f μ ≤ f p := by
    intro μ hμ
    by_cases hμM : μ ≤ M
    · exact hpmax ⟨hμ, hμM⟩
    · have h1 : f μ < f lam0 := hL μ (lt_of_le_of_lt (le_max_left _ _) (not_le.1 hμM))
      exact h1.le.trans (hpmax ⟨h0, le_max_right _ _⟩)
  set S := {μ | μ ∈ Icc 0 M ∧ f p ≤ f μ}
  have hSne : S.Nonempty := ⟨p, hpK, le_rfl⟩
  have hSbdd : BddAbove S := ⟨M, fun μ hμ => hμ.1.2⟩
  set s := sSup S
  have hps : p ≤ s := le_csSup hSbdd ⟨hpK, le_rfl⟩
  have hs0 : 0 ≤ s := hpK.1.trans hps
  have hfs : f p ≤ f s := by
    by_contra hlt
    push Not at hlt
    have hev := husc s hs0 (f p) hlt
    rw [eventually_nhdsWithin_iff] at hev
    have hfr := mem_closure_iff_frequently.1 (csSup_mem_closure hSne hSbdd)
    obtain ⟨x, hxS, hx⟩ := (hfr.and_eventually hev).exists
    exact absurd (hx (hxS.1.1 : (0:ℝ) ≤ x)) (not_lt.2 hxS.2)
  have hbest : ∀ μ, 0 ≤ μ → f μ ≤ f s := fun μ hμ => (hglob μ hμ).trans hfs
  refine ⟨s, ⟨hs0, hbest⟩, fun μ hμ => ?_⟩
  obtain ⟨hμ0, hμmax⟩ := hμ
  have hμL : μ ≤ L := by
    by_contra h
    have := hL μ (not_le.1 h)
    have := hμmax lam0 h0
    simp only [hf] at *
    linarith
  have hμS : μ ∈ S := ⟨⟨hμ0, hμL.trans (le_max_left _ _)⟩, hμmax p hpK.1⟩
  exact le_csSup hSbdd hμS

end DP
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace DP

/-! ## Gaussian facts (fork DA) -/

/-! ## The cost (fork DA) -/

/-! ## Expected transfer analysis, general signal density (fork DB) -/

/-! ## Main (fork DM) -/

lemma DM_cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc]
    constructor <;> [linarith [abs_le.mp (h.trans (le_abs_self d)), neg_abs_le d]; 
      linarith [abs_le.mp (h.trans (le_abs_self d)), le_abs_self d]]

lemma DM_ccost_zero : ccost 0 = 0 := by
  unfold ccost
  have h := Gc_le 0 le_rfl
  simp only [Real.sqrt_zero, mul_zero, zero_mul] at h ⊢
  apply max_eq_left
  norm_num
  linarith

lemma DM_E_contOn_Ici {t : ℝ → ℝ} (ht : IsAdmissible t) :
    ContinuousOn (fun lam => E gphi lam t) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ x from hx) with h | h
  · subst h
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h0 : E gphi 0 t = 0 := by simp [E]
    show Tendsto (fun lam => E gphi lam t) (𝓝[>] 0) (𝓝 (E gphi 0 t))
    rw [h0]
    exact E_tendsto_zero gphi_signal ht
  · exact ((E_contOn gphi_signal ht) x h).continuousAt (Ioi_mem_nhds h) |>.continuousWithinAt

lemma wellPosed_ccost : WellPosed gphi ccost := by
  intro t ht
  by_cases h0 : E gphi (1 / 16) t = 0
  · have hz : ∀ lam, E gphi lam t = 0 :=
      E_zero_all gphi_signal gphi_pos ht (by norm_num) h0
    obtain ⟨L, hL⟩ := ccost_gap 1 one_pos
    refine wellPosedFor_of (lam0 := 0) (L := L) ?_ le_rfl ?_
    · have : (fun lam => E gphi lam t - ccost lam) = fun lam => 0 - ccost lam := by
        funext lam; rw [hz]
      rw [this]
      exact ((continuous_const.sub ccost_cont).continuousOn).upperSemicontinuousOn
    · intro lam hlam
      rw [hz, hz, DM_ccost_zero]
      linarith [(hL lam hlam).2]
  · have hpos : 0 < E gphi (1 / 16) t :=
      lt_of_le_of_ne (E_nonneg gphi_signal ht _) (Ne.symm h0)
    obtain ⟨L, hL⟩ := ccost_gap (E gphi (1 / 16) t) hpos
    refine wellPosedFor_of (lam0 := 1 / 16) (L := L) ?_ (by norm_num) ?_
    · exact ((DM_E_contOn_Ici ht).sub ccost_cont.continuousOn).upperSemicontinuousOn
    · intro lam hlam
      rw [ccost_small]
      have h1 := E_le_one gphi_signal ht lam
      linarith [(hL lam hlam).1]

/-- The induced precision is a best precision (under well-posedness and `c 0 = 0`). -/
lemma DM_precision_best {t : ℝ → ℝ} (ht : IsAdmissible t) :
    IsBestPrecision (fun lam => E gphi lam t) ccost (inducedPrecision gphi ccost t) := by
  obtain ⟨lg, hlg⟩ := wellPosed_ccost t ht
  have hpart : 0 ≤ E gphi lg t - ccost lg := by
    have := hlg.1.2 0 le_rfl
    have h0 : E gphi 0 t = 0 := by simp [E]
    simp only [h0, DM_ccost_zero] at this
    linarith
  have hex : ∃ lam, IsGreatest {μ | IsBestPrecision (fun lam => E gphi lam t) ccost μ} lam ∧
      0 ≤ E gphi lam t - ccost lam := ⟨lg, hlg, hpart⟩
  unfold inducedPrecision precisionOf
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1.1

lemma unbounded (n : ℝ) : ∃ d, 0 ≤ d ∧ n < inducedPrecision gphi ccost (cutoff d) := by
  set N := max n 0 with hN
  have hN0 : 0 ≤ N := le_max_right _ _
  have hg1 := Gc_one_pos
  set u : ℝ := 2 * N + 2 + N / Gc 1 with hu
  have hNG : 0 ≤ N / Gc 1 := div_nonneg hN0 hg1.le
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  have hu2 : 0 < u ^ 2 := by positivity
  set d : ℝ := 1 / u ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  set l1 : ℝ := u ^ 4 with hl1
  have hl10 : 0 ≤ l1 := by positivity
  refine ⟨d, hd0, ?_⟩
  have hbest := DM_precision_best (DM_cutoff_admissible d)
  set p := inducedPrecision gphi ccost (cutoff d) with hp
  have hEc : ∀ lam, 0 ≤ lam → E gphi lam (cutoff d) = Gc (lam * d) := by
    intro lam hlam
    rw [(cutoff_truthful gphi gphi_signal d lam hd0 hlam).2]
    rfl
  -- value at l1
  have hsq1 : Real.sqrt l1 = u ^ 2 := by
    rw [hl1, show u ^ 4 = (u ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq hu2.le
  have hsq2 : Real.sqrt (Real.sqrt l1) = u := by
    rw [hsq1]; exact Real.sqrt_sq hu0.le
  have hl1d : l1 * d = u ^ 2 := by
    rw [hl1, hd]; field_simp
  have hval : min (Gc (u ^ 2)) (1 / (1 + u)) ≤ E gphi l1 (cutoff d) - ccost l1 := by
    rw [hEc l1 hl10, hl1d]
    unfold ccost
    rw [hsq2, hsq1]
    rcases le_total 0 (Gc (u ^ 2) - 1 / (1 + u)) with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; simp
  -- lower bound of the value
  have hGu : Gc 1 ≤ Gc (u ^ 2) := Gc_mono (by nlinarith)
  have hNu : N / u ^ 2 < Gc (u ^ 2) := by
    rw [div_lt_iff₀ hu2]
    have : N < Gc 1 * u := by
      have h1 : Gc 1 * (N / Gc 1) = N := by field_simp
      have h2 : Gc 1 * u = Gc 1 * (2 * N + 2) + Gc 1 * (N / Gc 1) := by rw [hu]; ring
      nlinarith
    nlinarith
  have hNu2 : N / u ^ 2 < 1 / (1 + u) := by
    rw [div_lt_div_iff₀ hu2 (by linarith)]
    nlinarith
  have hlow : N / u ^ 2 < E gphi l1 (cutoff d) - ccost l1 :=
    lt_of_lt_of_le (lt_min hNu hNu2) hval
  -- upper bound below N
  by_contra hcon
  rw [not_lt] at hcon
  have hpN : p ≤ N := hcon.trans (le_max_left _ _)
  have hp0 : 0 ≤ p := hbest.1
  have hup : E gphi p (cutoff d) - ccost p ≤ N / u ^ 2 := by
    rw [hEc p hp0]
    have h1 := Gc_le (p * d) (mul_nonneg hp0 hd0)
    have h2 := gphi_zero_le
    have h3 := ccost_nonneg p
    have h4 : p * d ≤ N * d := mul_le_mul_of_nonneg_right hpN hd0
    have h5 : N * d = N / u ^ 2 := by rw [hd]; ring
    have h6 : 0 ≤ p * d := mul_nonneg hp0 hd0
    have h7 : 2 * (p * d) * gphi 0 ≤ p * d := by nlinarith [gphi_pos 0]
    linarith
  have := hbest.2 l1 hl10
  linarith

/-- Theorem 2 fails for the Gaussian signal and the cost `ccost`. -/
theorem not_theorem_2 :
    ¬ (∀ (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
      (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosed ϕ c)
      (hpos : ∃ t, IsAdmissible t ∧ 0 < inducedPrecision ϕ c t),
      ∃ dstar, IsDstar ϕ c dstar ∧ IsOptimal ϕ c (cutoff dstar)) := by
  intro H
  obtain ⟨d0, hd0, hp0⟩ := unbounded 0
  obtain ⟨ds, -, hopt⟩ := H gphi gphi_signal gphi_IEA ccost
    (ccost_cont.lowerSemicontinuous.lowerSemicontinuousOn _) wellPosed_ccost
    ⟨cutoff d0, DM_cutoff_admissible d0, hp0⟩
  obtain ⟨d1, hd1, hp1⟩ := unbounded (inducedPrecision gphi ccost (cutoff ds))
  exact absurd (hopt.2.1 _ (DM_cutoff_admissible d1)) (not_le.mpr hp1)

/-- Theorem 1 fails for the Gaussian signal: (3) holds but (1) fails for `ccost`. -/
theorem not_theorem_1 :
    ¬ (∀ (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ),
      List.TFAE
        [∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) → WellPosed ϕ c →
            ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
          ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
            ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosed ϕ c → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
          IncreasingElasticityAbove ϕ 1]) := by
  intro H
  have h := H gphi gphi_signal
  have h31 := (h.out 0 2).mpr gphi_IEA
  obtain ⟨ds, -, hopt⟩ := h31 ccost (ccost_cont.lowerSemicontinuous.lowerSemicontinuousOn _)
    wellPosed_ccost
  obtain ⟨d1, hd1, hp1⟩ := unbounded (inducedPrecision gphi ccost (cutoff ds))
  exact absurd (hopt.2.1 _ (DM_cutoff_admissible d1)) (not_le.mpr hp1)

end DP
end IncentInfoAcq


open IncentInfoAcq

theorem solution :
    ¬ (∀ (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ),
      List.TFAE
        [∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) → WellPosed ϕ c →
            ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
          ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
            ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosed ϕ c → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
          IncreasingElasticityAbove ϕ 1]) :=
  IncentInfoAcq.DP.not_theorem_1

