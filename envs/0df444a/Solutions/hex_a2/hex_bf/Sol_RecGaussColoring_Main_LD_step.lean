-- Prove2me | solution 1 for RecGaussColoring.Main.LD.step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:38.073987+00:00
-- url     : https://prove2.me/submissions/b67dbbc0-e2d5-4565-aa55-e4b62f072e8e

import Theorems.hex_48.hex_b7.Thm_RecGaussColoring_Main_lemma_2_4
import Theorems.hex_1b.hex_45.Thm_RecGaussColoring_Main_fact_2_3
import Definitions.hex_58.hex_96.Def_OAIQWGP000
import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params
import Theorems.hex_97.hex_b8.Thm_RecGaussColoring_Main_LD_inner_tail
import Theorems.hex_c9.hex_c8.Thm_RecGaussColoring_Main_LD_VV_spec

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD
open RecGaussColoring.Main Cohen2019.Robust

theorem Phi_eq_Q (a : ℝ) : Phi a = OAI.GaussianPropeller.Quantile.Φ a := by
  have hφ : OAI.GaussianPropeller.Quantile.φ = gaussianPDFReal 0 1 := by
    funext x
    simp [OAI.GaussianPropeller.Quantile.φ, gaussianPDFReal]
  symm
  calc OAI.GaussianPropeller.Quantile.Φ a = ∫x in Set.Iic a, gaussianPDFReal 0 1 x := by
          rw [OAI.GaussianPropeller.Quantile.Φ, hφ]
    _ = (gaussianReal 0 1).real (Set.Iic a) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal) ≠ 0),
        ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
    _ = cdf (gaussianReal 0 1) a := (cdf_eq_real _ _).symm

theorem Phi_strictMono : StrictMono Phi := by
  intro a b h; rw [Phi_eq_Q, Phi_eq_Q]; exact OAI.GaussianPropeller.Quantile.strictMono_Φ h

theorem Phi_mono : Monotone Phi := Phi_strictMono.monotone

theorem Phi_neg (z : ℝ) : Phi (-z) = PhiTail z := by
  unfold PhiTail; rw [Phi_eq_Q, Phi_eq_Q, OAI.GaussianPropeller.Quantile.Φ_neg]

theorem Phi_pos (z : ℝ) : 0 < Phi z := by rw [Phi_eq_Q]; exact OAI.GaussianPropeller.Quantile.Φ_pos z

theorem Phi_lt_one (z : ℝ) : Phi z < 1 := by
  rw [Phi_eq_Q]; exact OAI.GaussianPropeller.Quantile.Φ_lt_one z

theorem PhiTail_pos (z : ℝ) : 0 < PhiTail z := by unfold PhiTail; linarith [Phi_lt_one z]
theorem PhiTail_lt_one (z : ℝ) : PhiTail z < 1 := by unfold PhiTail; linarith [Phi_pos z]

/-- `Φ⁻¹(y) ≤ x` whenever `y ≤ Φ(x)` (any `y`, using the junk value 0 when unbounded). -/
theorem PhiInvReal_le {y x : ℝ} (hx0 : 0 ≤ x) (h : y ≤ Phi x) : PhiInvReal y ≤ x := by
  unfold PhiInvReal
  by_cases hy : 0 < y
  · have hev : ∀ᶠ m in atBot, Phi m < y := by
      have := OAI.GaussianPropeller.Quantile.tendsto_Φ_atBot
      have h2 : Tendsto Phi atBot (𝓝 0) := by
        simpa [funext Phi_eq_Q] using this
      exact h2.eventually (gt_mem_nhds hy)
    obtain ⟨m, hm⟩ := hev.exists
    have hbdd : BddBelow {t : ℝ | y ≤ Phi t} := by
      refine ⟨m, fun t ht => ?_⟩
      by_contra hlt; push Not at hlt
      have := Phi_mono hlt.le; simp only [Set.mem_setOf_eq] at ht; linarith
    exact csInf_le hbdd h
  · push Not at hy
    have : {t : ℝ | y ≤ Phi t} = Set.univ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; linarith [Phi_pos t]
    rw [this, Real.sInf_univ]; exact hx0

/-- `κ ≤ Φ⁻¹(y)` whenever `Φ(κ) ≤ y < 1`. -/
theorem le_PhiInvReal {y κ : ℝ} (hy : y < 1) (h : Phi κ ≤ y) : κ ≤ PhiInvReal y := by
  unfold PhiInvReal
  have hev : ∀ᶠ m in atTop, y < Phi m := by
    have := OAI.GaussianPropeller.Quantile.tendsto_Φ_atTop
    have h2 : Tendsto Phi atTop (𝓝 1) := by simpa [funext Phi_eq_Q] using this
    exact h2.eventually (lt_mem_nhds hy)
  obtain ⟨m, hm⟩ := hev.exists
  refine le_csInf ⟨m, hm.le⟩ (fun t ht => ?_)
  simp only [Set.mem_setOf_eq] at ht
  exact (Phi_strictMono.le_iff_le).1 (h.trans ht)

/-- One-dimensional Gaussian tail: for `‖x‖ ≤ 1` and `a ≥ 0`, `P(a ≤ ⟪g,x⟫) ≤ exp(-a²/2)`. -/
theorem prob_inner_ge_le {d : ℕ} (x : Space d) (hx : ‖x‖ ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    gaussProb {g : Space d | a ≤ ⟪g, x⟫} ≤ Real.exp (-a^2/2) := by
  set X : Space d → ℝ := fun g => ⟪x, g⟫
  have hlaw : HasGaussianLaw X (stdGaussian (Space d)) :=
    (IsGaussian.hasGaussianLaw_id).map_fun (innerSL ℝ x)
  have hmap := hlaw.map_eq_gaussianReal
  set v := Var[X; stdGaussian (Space d)].toNNReal
  have hmean : (stdGaussian (Space d))[X] = 0 := by
    have := integral_strongDual_stdGaussian (E := Space d) (innerSL ℝ x)
    simpa [X] using this
  have hvar : (v : ℝ) ≤ 1 := by
    have h1 := variance_dual_stdGaussian (E := Space d) (innerSL ℝ x)
    have h2 : ‖innerSL ℝ x‖ = ‖x‖ := innerSL_apply_norm ℝ x
    simp only [v]
    have h3 : Var[X; stdGaussian (Space d)] = ‖x‖^2 := by rw [← h2, ← h1]; rfl
    rw [h3, Real.coe_toNNReal _ (by positivity)]
    nlinarith [norm_nonneg x]
  rw [hmean] at hmap
  have hint : Integrable (fun g => Real.exp (a * X g)) (stdGaussian (Space d)) := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) a
    rw [← hmap] at this
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).1 this
  have hb := measure_ge_le_exp_mul_mgf (μ := stdGaussian (Space d)) (X := X) a ha hint
  rw [mgf_gaussianReal hmap] at hb
  unfold gaussProb
  have hset : {g : Space d | a ≤ ⟪g, x⟫} = {g | a ≤ X g} := by
    ext g; simp [X, real_inner_comm]
  rw [hset]
  refine hb.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : (v:ℝ) * a^2 ≤ a^2 := by nlinarith [sq_nonneg a, v.2]
  nlinarith


/-- Independence of a projection and a family of orthogonal projections. -/
theorem indep_inter {d : ℕ} (x : Space d) (Y : Finset (Space d)) (hY : ∀ y ∈ Y, ⟪y, x⟫ = 0)
    (a b : ℝ) :
    gaussProb ({g : Space d | a ≤ ⟪g, x⟫} ∩ {g | ∀ y ∈ Y, ⟪g, y⟫ ≤ b}) =
      gaussProb {g : Space d | a ≤ ⟪g, x⟫} * gaussProb {g : Space d | ∀ y ∈ Y, ⟪g, y⟫ ≤ b} := by
  set μ := stdGaussian (Space d)
  let X : Unit → Space d → ℝ := fun _ g => ⟪x, g⟫
  let Z : Y → Space d → ℝ := fun j g => ⟪(j : Space d), g⟫
  let L : Space d →L[ℝ] (Unit → ℝ) × (Y → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit => innerSL ℝ x).prod
      (ContinuousLinearMap.pi fun j : Y => innerSL ℝ (j : Space d))
  have hlaw : HasGaussianLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Z j ω)) μ := by
    have := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
    exact this
  have hcov : ∀ i j, cov[X i, Z j; μ] = 0 := by
    intro i j
    have h1 := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id x (j : Space d)
    rw [covarianceBilin_stdGaussian] at h1
    change cov[fun u => ⟪x, u⟫, fun u => ⟪(j : Space d), u⟫; μ] = 0
    rw [← h1]
    have := hY j j.2
    rw [real_inner_comm] at this
    exact this
  have hind := hlaw.indepFun_of_covariance_eval hcov
  have hs : MeasurableSet {h : Unit → ℝ | a ≤ h ()} :=
    measurableSet_le measurable_const (measurable_pi_apply _)
  have ht : MeasurableSet {h : Y → ℝ | ∀ j, h j ≤ b} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
  have key := hind.measure_inter_preimage_eq_mul _ _ hs ht
  have e1 : (fun ω (i : Unit) => X i ω) ⁻¹' {h : Unit → ℝ | a ≤ h ()} =
      {g : Space d | a ≤ ⟪g, x⟫} := by
    ext g; simp [X, real_inner_comm]
  have e2 : (fun ω (j : Y) => Z j ω) ⁻¹' {h : Y → ℝ | ∀ j, h j ≤ b} =
      {g : Space d | ∀ y ∈ Y, ⟪g, y⟫ ≤ b} := by
    ext g; simp [Z, real_inner_comm]
  rw [e1, e2] at key
  unfold gaussProb
  simp only [measureReal_def]
  change (μ _).toReal = (μ _).toReal * (μ _).toReal
  rw [key, ENNReal.toReal_mul]

lemma uu_pos {U σ : ℝ} (hσ : 0 < σ) : 0 < uu U σ := Real.sqrt_pos.2 (by positivity)
lemma uu_sq {U σ : ℝ} (hσ : 0 < σ) : (uu U σ)^2 = U^2 + σ := Real.sq_sqrt (by positivity)

lemma vs_pos {ξ u : ℝ} (hξ : ξ ≤ 1) (hu : 0 < u) : 0 < vs ξ u := by
  unfold vs; apply div_pos _ hu
  have : (1:ℝ) < Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma sqrt3_sub_sq_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) : (Real.sqrt 3 - ξ)^2 ≤ 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (1:ℝ) ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- `G ≥ 3(1+c)σ/ū²`. -/
lemma GG_lower {c ξ U σ : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hU : 1/(1+c) ≤ U^2) :
    3*(1+c)*σ / (uu U σ)^2 ≤ GG c ξ (uu U σ) := by
  have hu := uu_pos (U := U) hσ
  have hu2 := uu_sq (U := U) hσ
  unfold GG RR vs
  rw [div_pow]
  have h3 := sqrt3_sub_sq_le hξ0 hξ1
  have hu2p : 0 < (uu U σ)^2 := by positivity
  have hcu : 1 ≤ (1+c) * U^2 := by
    rw [div_le_iff₀ (by linarith)] at hU; linarith
  rw [div_le_iff₀ hu2p]
  have : (Real.sqrt 3 - ξ)^2 / (uu U σ)^2 * (uu U σ)^2 = (Real.sqrt 3 - ξ)^2 := by
    field_simp
  rw [sub_mul, this, hu2]
  nlinarith


lemma tau_sub_vs {c ξ u : ℝ} (hv : 0 < vs ξ u) : tau c ξ u - vs ξ u = GG c ξ u / vs ξ u := by
  unfold tau GG; field_simp

lemma K0_sq_identity {c ξ u ε : ℝ} (hv : 0 < vs ξ u)
    (harg : 0 ≤ 2 * RR c ξ * GG c ξ u / (vs ξ u)^2 - ε) :
    (K0 c ξ u ε)^2 = (tau c ξ u)^2 - 2 * RR c ξ - ε := by
  unfold K0; rw [Real.sq_sqrt harg]; unfold tau GG; field_simp

lemma c1_pos {c B : ℝ} (hc : 0 < c) : 0 < c1 c B := by unfold c1; positivity

lemma P_lower {c ξ U σ B : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) :
    c1 c B * σ ≤ 2 * RR c ξ * GG c ξ (uu U σ) := by
  have hG := GG_lower (U := U) hc hξ0 hξ1 hσ hU
  have hu2 := uu_sq (U := U) hσ
  have hu2le : (uu U σ)^2 ≤ B^2 + 1 := by
    rw [hu2]; have : U^2 ≤ B^2 := by
      have := sq_abs U; nlinarith [abs_nonneg U]
    linarith
  have h1 : 3*(1+c)*σ / (B^2+1) ≤ 3*(1+c)*σ / (uu U σ)^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (uu_pos hσ) 2) hu2le
  have hR : 3 ≤ 2 * RR c ξ := by unfold RR; linarith
  have hGp : 0 ≤ GG c ξ (uu U σ) := le_trans (by positivity) hG
  unfold c1
  calc 9*(1+c)/(B^2+1) * σ = 3 * (3*(1+c)*σ / (B^2+1)) := by ring
    _ ≤ 3 * GG c ξ (uu U σ) := by linarith
    _ ≤ 2 * RR c ξ * GG c ξ (uu U σ) := by nlinarith

lemma vs_sq_le {c ξ U σ : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hU : 1/(1+c) ≤ U^2) : (vs ξ (uu U σ))^2 ≤ 3*(1+c) := by
  have hu2 := uu_sq (U := U) hσ
  have hu : 0 < uu U σ := uu_pos hσ
  unfold vs; rw [div_pow, div_le_iff₀ (by positivity), hu2]
  have h3 := sqrt3_sub_sq_le hξ0 hξ1
  have hcu : 1 ≤ (1+c) * U^2 := by
    rw [div_le_iff₀ (by linarith)] at hU; linarith
  nlinarith

lemma prob_A_le {d : ℕ} (x : Space d) (hx : ‖x‖ ≤ 1) (lam ξ t : ℝ) (hlam : 0 ≤ lam) (ht : 0 < t)
    (hξ : 0 ≤ ξ) :
    gaussProb {g : Space d | lam*t - ξ*t ≤ ⟪g, x⟫} ≤ Real.exp (-((lam^2 - 2*lam*ξ)*t^2)/2) := by
  by_cases h : ξ ≤ lam
  · have h1 := prob_inner_ge_le x hx ((lam - ξ)*t) (mul_nonneg (by linarith) ht.le)
    have e : {g : Space d | lam*t - ξ*t ≤ ⟪g, x⟫} = {g | (lam - ξ)*t ≤ ⟪g, x⟫} := by
      ext g; simp only [Set.mem_setOf_eq]; rw [sub_mul]
    rw [e]; refine h1.trans (Real.exp_le_exp.2 ?_)
    nlinarith [sq_nonneg ξ, sq_nonneg t, mul_nonneg (sq_nonneg ξ) (sq_nonneg t)]
  · push Not at h
    have : (lam^2 - 2*lam*ξ) ≤ 0 := by nlinarith
    have h2 : 0 ≤ -((lam^2 - 2*lam*ξ)*t^2)/2 := by
      have : (lam^2 - 2*lam*ξ)*t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg t)
      linarith
    calc gaussProb {g : Space d | lam*t - ξ*t ≤ ⟪g, x⟫} ≤ 1 := by
          unfold gaussProb; exact measureReal_le_one
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.2 h2

set_option maxHeartbeats 1000000 in
/-- One instance of the cover-composition bound (union bound (2.4) with (2.10)). -/
theorem instance_bound {d : ℕ} (X : Finset (Space d)) (Y : Space d → Finset (Space d))
    (c t ξ σ ε lam E U B V eX fX lX eY fY nY lY : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ0 : 0 < σ)
    (hlamB : lam ≤ B) (hUB : |U| ≤ B)
    (hE0 : 0 ≤ E) (hlam0 : 0 ≤ lam) (hlamE : lam ≤ Real.sqrt E) (hU : 1/(1+c) ≤ U^2)
    (hXc : IsCover X (lam*t - eX) (Real.exp (-fX))) (hXn : ∀ x ∈ X, ‖x‖ ≤ 1)
    (hXcard : Real.log (X.card : ℝ) ≤ E/2*t^2 + lX)
    (hYall : ∀ x ∈ X, (∀ y ∈ Y x, ⟪y,x⟫ = 0) ∧
        IsCover (Y x) (Real.sqrt 3*t - eY) (Real.exp (-fY)) ∧
        (∀ y ∈ Y x, ‖y‖ ≤ U + nY) ∧ Real.log ((Y x).card : ℝ) ≤ 3*(1+c)/2*t^2 + lY)
    (heX : eX ≤ ξ*t) (hfX : fX ≤ ξ*t^2) (hlX : lX ≤ ξ*t^2) (heY : eY < ξ*t)
    (hfY : fY ≤ ξ*t^2) (hnY : nY ≤ ξ) (hlY : lY ≤ ξ*t^2)
    (hn1 : 2*B*ξ + ξ^2 ≤ σ) (hε0 : 0 ≤ ε)
    (hK : 1 ≤ K0 c ξ (uu U σ) ε * t)
    (hε : 2 * Real.log (2*Real.sqrt (2*Real.pi) * (tau c ξ (uu U σ) * t)) ≤ ε * t^2)
    (hVpos : 0 < V)
    (hV : (Real.sqrt ((E - lam^2)+σ) + Real.sqrt (2*ξ)) * (GG c ξ (uu U σ) / vs ξ (uu U σ)) ≤
      V / uu U σ * (K0 c ξ (uu U σ) ε - Real.sqrt (2*ξ)))
    (hn2 : ξ*(1+B) ≤ σ/4) (hn3 : ξ*t^2 + Real.log 2 ≤ σ/4*t^2) :
    Real.exp (-(ξ*t^2 + Real.log 2)) ≤ gaussProb {g : Space d | ∃ x ∈ X, ∃ y ∈ Y x,
      lam*t - ξ*t ≤ ⟪g, x⟫ ∧ (Real.sqrt 3 - ξ)*t - V*t ≤ ⟪g, y⟫} := by
  classical
  set thr := (Real.sqrt 3 - ξ)*t - V*t with hthr
  set D := E - lam^2 with hDdef
  have hD : 0 ≤ D := by
    have : lam^2 ≤ E := by
      have := pow_le_pow_left₀ hlam0 hlamE 2; rwa [Real.sq_sqrt hE0] at this
    linarith
  let A : Space d → Set (Space d) := fun x => {g | lam*t - ξ*t ≤ ⟪g, x⟫}
  let Bs : Space d → Set (Space d) := fun x => {g | ∀ y ∈ Y x, ⟪g, y⟫ ≤ thr}
  set C := {g : Space d | ∃ x ∈ X, ∃ y ∈ Y x, lam*t - ξ*t ≤ ⟪g, x⟫ ∧ thr ≤ ⟪g, y⟫} with hCdef
  have hcov : Real.exp (-(ξ*t^2)) ≤ gaussProb (⋃ x ∈ X, A x) := by
    have h1 : Real.exp (-(ξ*t^2)) ≤ Real.exp (-fX) := Real.exp_le_exp.2 (by linarith)
    refine h1.trans (hXc.trans ?_)
    unfold gaussProb; refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro g ⟨x, hx, hgx⟩
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, by simp only [A, Set.mem_setOf_eq]; linarith⟩
  have hsub : (⋃ x ∈ X, A x) ⊆ C ∪ ⋃ x ∈ X, (A x ∩ Bs x) := by
    intro g hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨x, hx, hgx⟩ := hg
    by_cases h : ∃ y ∈ Y x, thr ≤ ⟪g, y⟫
    · left; obtain ⟨y, hy, h⟩ := h; exact ⟨x, hx, y, hy, hgx, h⟩
    · right; push Not at h
      simp only [Set.mem_iUnion]
      exact ⟨x, hx, hgx, fun y hy => (h y hy).le⟩
  have hU1 : gaussProb (⋃ x ∈ X, A x) ≤ gaussProb C + ∑ x ∈ X, gaussProb (A x ∩ Bs x) := by
    unfold gaussProb
    calc (stdGaussian (Space d)).real (⋃ x ∈ X, A x)
        ≤ (stdGaussian (Space d)).real (C ∪ ⋃ x ∈ X, (A x ∩ Bs x)) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (stdGaussian (Space d)).real C +
          (stdGaussian (Space d)).real (⋃ x ∈ X, (A x ∩ Bs x)) := measureReal_union_le _ _
      _ ≤ _ := by
          gcongr
          exact measureReal_biUnion_finset_le X _
  have hterm : ∀ x ∈ X, gaussProb (A x ∩ Bs x) ≤
      Real.exp (-((lam^2 - 2*lam*ξ)*t^2)/2) * Real.exp (-((D+σ)*t^2)/2) := by
    intro x hx
    obtain ⟨horth, hYc, hYn, hYcard⟩ := hYall x hx
    rw [indep_inter x (Y x) horth (lam*t - ξ*t) thr]
    have hA := prob_A_le x (hXn x hx) lam ξ t hlam0 ht hξ0.le
    have hB := inner_tail (Y x) c t ξ σ ε U B V nY lY D hc ht hξ0 hξ1 hσ0 hUB hU hD eY fY hYc
      heY hfY hYn hYcard hnY hlY hn1 hε0 hK hε hVpos hV
    exact mul_le_mul hA hB (by unfold gaussProb; exact measureReal_nonneg) (Real.exp_pos _).le
  have hcardX : (X.card : ℝ) ≤ Real.exp ((E/2 + ξ)*t^2) := by
    rcases Nat.eq_zero_or_pos X.card with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero]; exact (Real.exp_pos _).le
    have hr : (0:ℝ) < X.card := by exact_mod_cast h0
    rw [← Real.exp_log hr]; exact Real.exp_le_exp.2 (by nlinarith)
  have hsum : ∑ x ∈ X, gaussProb (A x ∩ Bs x) ≤ Real.exp (-(σ/4*t^2)) := by
    calc ∑ x ∈ X, gaussProb (A x ∩ Bs x)
        ≤ ∑ x ∈ X, Real.exp (-((lam^2 - 2*lam*ξ)*t^2)/2) * Real.exp (-((D+σ)*t^2)/2) :=
          Finset.sum_le_sum hterm
      _ = (X.card : ℝ) * (Real.exp (-((lam^2 - 2*lam*ξ)*t^2)/2) * Real.exp (-((D+σ)*t^2)/2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((E/2 + ξ)*t^2) *
            (Real.exp (-((lam^2 - 2*lam*ξ)*t^2)/2) * Real.exp (-((D+σ)*t^2)/2)) :=
          mul_le_mul_of_nonneg_right hcardX (by positivity)
      _ = Real.exp ((E/2 + ξ)*t^2 - ((lam^2 - 2*lam*ξ)*t^2)/2 - ((D+σ)*t^2)/2) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(σ/4*t^2)) := by
          apply Real.exp_le_exp.2
          have e : (E/2 + ξ)*t^2 - ((lam^2 - 2*lam*ξ)*t^2)/2 - ((D+σ)*t^2)/2 =
              (ξ + lam*ξ - σ/2) * t^2 := by rw [hDdef]; ring
          rw [e]
          have : ξ + lam*ξ - σ/2 ≤ -(σ/4) := by nlinarith
          nlinarith [sq_nonneg t]
  have hfin : Real.exp (-(σ/4*t^2)) ≤ Real.exp (-(ξ*t^2 + Real.log 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have hhalf : Real.exp (-(ξ*t^2 + Real.log 2)) = Real.exp (-(ξ*t^2)) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]; ring
  have : gaussProb C ≥ Real.exp (-(ξ*t^2)) - Real.exp (-(ξ*t^2 + Real.log 2)) := by linarith
  rw [hhalf] at this ⊢
  linarith

lemma Kc_ge_one {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) : 1 ≤ Kc c B := by
  unfold Kc
  have h1 : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have h2 : 1 ≤ (3*(1+c)+1)*(B+1) := by nlinarith
  nlinarith

lemma tau_le {c ξ U σ B : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1/2) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hUB : |U| ≤ B) :
    tau c ξ (uu U σ) ≤ (3*(1+c)+1)*(B+1) := by
  have hu := uu_pos (U := U) hσ0
  have hu2 := uu_sq (U := U) hσ0
  have hB : 0 ≤ B := le_trans (abs_nonneg U) hUB
  have hs3 : (3:ℝ)/2 ≤ Real.sqrt 3 := by
    rw [show (3:ℝ)/2 = Real.sqrt ((3/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hden : 1 ≤ Real.sqrt 3 - ξ := by linarith
  have huB : uu U σ ≤ B + 1 := by
    have : (uu U σ)^2 ≤ (B+1)^2 := by
      rw [hu2]; have := sq_abs U; nlinarith [abs_nonneg U]
    exact (pow_le_pow_iff_left₀ hu.le (by linarith) (by norm_num : (2:ℕ) ≠ 0)).1 this
  unfold tau vs RR
  rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  have h2R : 2 * (3 * (1 + c) / 2 + ξ) ≤ 3*(1+c)+1 := by linarith
  calc 2 * (3 * (1 + c) / 2 + ξ) * uu U σ ≤ (3*(1+c)+1) * (B+1) :=
        mul_le_mul h2R huB hu.le (by positivity)
    _ ≤ (3*(1+c)+1) * (B+1) * (Real.sqrt 3 - ξ) := by
        have : 0 ≤ (3*(1+c)+1) * (B+1) := by positivity
        nlinarith


lemma VV_pos {c B σ ξ ε D W : ℝ} (hσ : 0 < σ) (hξ : 0 ≤ ξ) (hc : 0 < c) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hom : om c B σ ε ≤ 1/2) : 0 < VV c B σ ξ ε D W := by
  unfold VV aa bb
  have h1 : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have h2 : 0 < Real.sqrt (σ + (6+4*c)*ξ) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < 1 - om c B σ ε := by linarith
  positivity



end RecGaussColoring.Main.LD

open RecGaussColoring.Main RecGaussColoring.Main.LD Cohen2019.Robust

set_option maxHeartbeats 1000000 in
theorem solution {d : ℕ} (X : Finset (Space d)) (Y : Space d → Finset (Space d))
    (c t ξ lam E U B eX fX lX eY fY nY lY : ℝ)
    (hc : 0 < c) (ht1 : 1 ≤ t) (hξt : 1/t ≤ ξ) (hξh : ξ ≤ 1/2)
    (hlamB : lam ≤ B) (hUB : |U| ≤ B)
    (hs1 : (2*B+1) * (Real.sqrt (Real.sqrt ξ))^3 ≤ 1)
    (hs2 : (Real.sqrt (Real.sqrt ξ))^3 * (1+B) ≤ 1/8)
    (hs3 : Real.sqrt (Real.sqrt ξ) ≤ 1)
    (hom : om c B (Real.sqrt (Real.sqrt ξ)) (epsF c B t) ≤ 1/2)
    (hKt : 1 + 2 * Real.log (Kc c B * t) ≤ c1 c B * t / (3*(1+c)))
    (ht8 : 8 * Real.log 2 ≤ t)
    (hE0 : 0 ≤ E) (hlam0 : 0 ≤ lam) (hlamE : lam ≤ Real.sqrt E) (hU : 1/(1+c) ≤ U^2)
    (hXc : IsCover X (lam*t - eX) (Real.exp (-fX))) (hXn : ∀ x ∈ X, ‖x‖ ≤ 1)
    (hXcard : Real.log (X.card : ℝ) ≤ E/2*t^2 + lX)
    (hYall : ∀ x ∈ X, (∀ y ∈ Y x, ⟪y,x⟫ = 0) ∧
        IsCover (Y x) (Real.sqrt 3*t - eY) (Real.exp (-fY)) ∧
        (∀ y ∈ Y x, ‖y‖ ≤ U + nY) ∧ Real.log ((Y x).card : ℝ) ≤ 3*(1+c)/2*t^2 + lY)
    (heX : eX ≤ ξ*t) (hfX : fX ≤ ξ*t^2) (hlX : lX ≤ ξ*t^2) (heY : eY < ξ*t)
    (hfY : fY ≤ ξ*t^2) (hnY : nY ≤ ξ) (hlY : lY ≤ ξ*t^2) :
    Real.exp (-(ξ*t^2 + Real.log 2)) ≤ gaussProb {g : Space d | ∃ x ∈ X, ∃ y ∈ Y x,
      lam*t - ξ*t ≤ ⟪g, x⟫ ∧ (Real.sqrt 3 - ξ)*t -
        VV c B (Real.sqrt (Real.sqrt ξ)) ξ (epsF c B t) (E - lam^2) (U^2 - 1/(1+c)) * t
          ≤ ⟪g, y⟫} := by
  have ht : 0 < t := by linarith
  have hB : 0 ≤ B := le_trans (abs_nonneg U) hUB
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξt
  set σ := Real.sqrt (Real.sqrt ξ) with hσdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (Real.sqrt_pos.2 hξ0)
  have hσ4 : σ^4 = ξ := by
    rw [hσdef, show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hξ0.le]
  have hσ3 : σ^3 ≤ 1/8 := by nlinarith [pow_pos hσ0 3]
  have hξσ8 : ξ ≤ σ/8 := by rw [← hσ4]; nlinarith [pow_pos hσ0 3]
  have hσt : 1/t ≤ σ := by
    have : σ^4 ≤ σ := by
      have := pow_le_pow_of_le_one hσ0.le hs3 (by norm_num : 1 ≤ 4); simpa using this
    linarith
  set eps := epsF c B t with hepsdef
  have hKc := Kc_ge_one (B := B) hc hB
  have hlog0 : 0 ≤ Real.log (Kc c B * t) := Real.log_nonneg (by nlinarith)
  have hepst : eps * t^2 = 2 * Real.log (Kc c B * t) := by
    rw [hepsdef]; unfold epsF; field_simp
  have hε0 : 0 ≤ eps := by rw [hepsdef]; unfold epsF; positivity
  have hn1 : 2*B*ξ + ξ^2 ≤ σ := by
    rw [← hσ4]
    have h7 : σ^7 ≤ σ^3 := pow_le_pow_of_le_one hσ0.le hs3 (by norm_num)
    have : 2*B*σ^4 + (σ^4)^2 = σ * (2*B*σ^3 + σ^7) := by ring
    rw [this]
    have : 2*B*σ^3 + σ^7 ≤ 1 := by nlinarith
    nlinarith
  have hn2 : ξ*(1+B) ≤ σ/4 := by rw [← hσ4]; nlinarith [pow_pos hσ0 3]
  have hn3 : ξ*t^2 + Real.log 2 ≤ σ/4*t^2 := by
    have h1 : σ/8 * t^2 ≥ t/8 := by
      have : σ * t ≥ 1 := by rw [div_le_iff₀ ht] at hσt; linarith
      nlinarith
    nlinarith
  have hu := uu_pos (U := U) hσ0
  have hς := vs_pos (by linarith : ξ ≤ 1) hu
  have hτpos : 0 < tau c ξ (uu U σ) := by
    unfold tau; apply div_pos _ hς; unfold RR; positivity
  have hε : 2 * Real.log (2*Real.sqrt (2*Real.pi) * (tau c ξ (uu U σ) * t)) ≤ eps * t^2 := by
    rw [hepst]
    have hτ := tau_le hc hξ0.le hξh hσ0 hs3 hUB
    have : 2*Real.sqrt (2*Real.pi) * (tau c ξ (uu U σ) * t) ≤ Kc c B * t := by
      unfold Kc
      have ha : 0 < 2*Real.sqrt (2*Real.pi) := by positivity
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ ht.le) ha.le
      calc _ ≤ _ := h
        _ = _ := by ring
    have := Real.log_le_log (by positivity) this
    linarith
  have hK : 1 ≤ K0 c ξ (uu U σ) eps * t := by
    have hP := P_lower (U := U) (B := B) hc hξ0.le (by linarith) hσ0 hs3 hUB hU
    have hς2 := vs_sq_le (U := U) (σ := σ) hc hξ0.le (by linarith) hσ0 hU
    have hc1 := c1_pos (B := B) hc
    set ς := vs ξ (uu U σ)
    have harg : 1/t^2 ≤ 2 * RR c ξ * GG c ξ (uu U σ) / ς^2 - eps := by
      have h1 : c1 c B * σ / (3*(1+c)) ≤ 2 * RR c ξ * GG c ξ (uu U σ) / ς^2 := by
        calc c1 c B * σ / (3*(1+c)) ≤ c1 c B * σ / ς^2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hς2
          _ ≤ _ := div_le_div_of_nonneg_right hP (by positivity)
      have h2 : c1 c B / (3*(1+c)*t) ≤ c1 c B * σ / (3*(1+c)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 ≤ σ * t := by rw [div_le_iff₀ ht] at hσt; linarith
        have hc13 : 0 ≤ c1 c B * (3*(1+c)) := by positivity
        calc c1 c B * (3*(1+c)) = c1 c B * (3*(1+c)) * 1 := by ring
          _ ≤ c1 c B * (3*(1+c)) * (σ * t) := mul_le_mul_of_nonneg_left this hc13
          _ = _ := by ring
      have h3 : 1/t^2 + eps ≤ c1 c B / (3*(1+c)*t) := by
        have e : eps = 2 * Real.log (Kc c B * t) / t^2 := by rw [hepsdef]; rfl
        rw [e, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + 2 * Real.log (Kc c B * t)) * (3*(1+c)) ≤ c1 c B * t := by
          rw [le_div_iff₀ (by positivity)] at hKt; linarith
        nlinarith
      linarith
    have hK0 : 1/t ≤ K0 c ξ (uu U σ) eps := by
      unfold K0
      rw [show 1/t = Real.sqrt (1/t^2) by
        rw [Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le, Real.sqrt_one]]
      exact Real.sqrt_le_sqrt harg
    rw [div_le_iff₀ ht] at hK0; linarith
  have hD : 0 ≤ E - lam^2 := by
    have := pow_le_pow_left₀ hlam0 hlamE 2; rw [Real.sq_sqrt hE0] at this; linarith
  have hW : 0 ≤ U^2 - 1/(1+c) := by linarith
  have hVpos := VV_pos (B := B) (ε := eps) hσ0 hξ0.le hc hD hW hom
  have hV := VV_spec (D := E - lam^2) hc hB hσ0 hs3 hσ4.symm hε0 hUB hU hD hom
  exact instance_bound X Y c t ξ σ eps lam E U B _ eX fX lX eY fY nY lY hc ht hξ0
    (by linarith) hσ0 hlamB hUB hE0 hlam0 hlamE hU hXc hXn hXcard hYall heX hfX hlX heY hfY
    hnY hlY hn1 hε0 hK hε hVpos hV hn2 hn3
