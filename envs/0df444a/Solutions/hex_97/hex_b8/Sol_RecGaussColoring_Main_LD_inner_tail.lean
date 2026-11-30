-- Prove2me | solution 1 for RecGaussColoring.Main.LD.inner_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:38.106083+00:00
-- url     : https://prove2.me/submissions/50b75312-abd6-4b72-a6b3-e6a3c504ad67

import Theorems.hex_48.hex_b7.Thm_RecGaussColoring_Main_lemma_2_4
import Theorems.hex_1b.hex_45.Thm_RecGaussColoring_Main_fact_2_3
import Definitions.hex_58.hex_96.Def_OAIQWGP000
import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params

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

/-- Lemma 2.4 applied to the rescaled family `Y/u`, with explicit bounds on the quantile terms. -/
theorem lowerTail_bound {d : ℕ} (Y : Finset (Space d)) (u : ℝ) (hu : 0 < u)
    (hYn : ∀ y ∈ Y, ‖y‖ ≤ u)
    (s T L q β₀ κ z : ℝ) (hs : 0 < s) (hT : s < T) (hL : 0 < L) (hq : 0 < q)
    (hp : q ≤ gaussProb {g : Space d | ∃ y ∈ Y, s * u < ⟪g, y⟫})
    (hβ0 : 0 ≤ β₀) (hβ : 1 - q ≤ Phi β₀)
    (hδ : (Y.card : ℝ) * PhiTail T ≤ PhiTail κ)
    (hz : (1 + L / (T - s)) * β₀ - L / (T - s) * κ ≤ -z) :
    gaussProb {g : Space d | ∀ y ∈ Y, ⟪g, y⟫ ≤ (s - L) * u} ≤ PhiTail z := by
  classical
  set N := Y.card
  let e := Y.equivFin
  let Yt : Fin N → Space d := fun i => u⁻¹ • ((e.symm i : Y) : Space d)
  have hYt : ∀ r, ‖Yt r‖ ≤ 1 := by
    intro r
    simp only [Yt, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hu]
    rw [inv_mul_le_iff₀ hu, mul_one]
    exact hYn _ (e.symm r).2
  have hne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with h | h
    · exfalso
      have : {g : Space d | ∃ y ∈ Y, s * u < ⟪g, y⟫} = ∅ := by
        ext g; simp [h]
      rw [this] at hp; simp [gaussProb] at hp; linarith
    · exact h
  have hN : (0:ℝ) < N := by exact_mod_cast hne.card_pos
  have hδ0 : 0 < (N:ℝ) * PhiTail T := mul_pos hN (PhiTail_pos T)
  have hδ1 : (N:ℝ) * PhiTail T < 1 := lt_of_le_of_lt hδ (PhiTail_lt_one κ)
  have h24 := lemma_2_4 d N Yt hYt s T L hs hT hL hδ0 hδ1
  have hinner : ∀ (g : Space d) (r : Fin N), ⟪g, Yt r⟫ = u⁻¹ * ⟪g, ((e.symm r : Y) : Space d)⟫ := by
    intro g r; simp [Yt, real_inner_smul_right]
  have hev1 : maxLowerEvent Yt (s - L) = {g : Space d | ∀ y ∈ Y, ⟪g, y⟫ ≤ (s - L) * u} := by
    ext g
    simp only [maxLowerEvent, Set.mem_setOf_eq, hinner]
    constructor
    · intro h y hy
      have := h (e ⟨y, hy⟩)
      simp only [Equiv.symm_apply_apply] at this
      rw [inv_mul_le_iff₀ hu] at this; linarith
    · intro h r
      rw [inv_mul_le_iff₀ hu]; have := h _ (e.symm r).2; linarith
  have hev2 : maxUpperProb Yt s = gaussProb {g : Space d | ∃ y ∈ Y, s * u < ⟪g, y⟫} := by
    unfold maxUpperProb
    congr 1
    ext g
    simp only [Set.mem_setOf_eq, hinner]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨_, (e.symm r).2, ?_⟩
      rw [lt_inv_mul_iff₀ hu] at hr; linarith
    · rintro ⟨y, hy, h⟩
      refine ⟨e ⟨y, hy⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      rw [lt_inv_mul_iff₀ hu]; linarith
  rw [hev1, hev2] at h24
  set p := gaussProb {g : Space d | ∃ y ∈ Y, s * u < ⟪g, y⟫}
  have hp0 : p ≠ 0 := by linarith
  unfold lowerTailBound at h24
  rw [if_neg hp0] at h24
  refine h24.trans ?_
  rw [← Phi_neg z]
  apply Phi_mono
  have ha : 0 ≤ L / (T - s) := div_nonneg hL.le (by linarith)
  have h1 : PhiInvReal (1 - p) ≤ β₀ := PhiInvReal_le hβ0 (by linarith)
  have h2 : κ ≤ PhiInvReal (1 - (N:ℝ) * PhiTail T) := by
    apply le_PhiInvReal (by linarith)
    have : Phi κ = 1 - PhiTail κ := by unfold PhiTail; ring
    rw [this]; linarith
  have h3 : (1 + L / (T - s)) * PhiInvReal (1 - p) ≤ (1 + L / (T - s)) * β₀ :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : L / (T - s) * κ ≤ L / (T - s) * PhiInvReal (1 - (N:ℝ) * PhiTail T) :=
    mul_le_mul_of_nonneg_left h2 ha
  linarith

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

end RecGaussColoring.Main.LD

open RecGaussColoring.Main RecGaussColoring.Main.LD Cohen2019.Robust

set_option maxHeartbeats 1000000 in
/-- The inner lower-tail estimate (2.10) for one `x`. -/
theorem solution {d : ℕ} (Yx : Finset (Space d)) (c t ξ σ ε U B V nY lY D : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ0 : 0 < σ)
    (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) (hD : 0 ≤ D)
    (eY fY : ℝ) (hcov : IsCover Yx (Real.sqrt 3*t - eY) (Real.exp (-fY)))
    (heY : eY < ξ*t) (hfY : fY ≤ ξ*t^2)
    (hcovs : ∀ y ∈ Yx, ‖y‖ ≤ U + nY) (hcard : Real.log (Yx.card:ℝ) ≤ 3*(1+c)/2*t^2 + lY)
    (hnY : nY ≤ ξ) (hlY : lY ≤ ξ*t^2)
    (hn1 : 2*B*ξ + ξ^2 ≤ σ) (hε0 : 0 ≤ ε)
    (hK : 1 ≤ K0 c ξ (uu U σ) ε * t)
    (hε : 2 * Real.log (2*Real.sqrt (2*Real.pi) * (tau c ξ (uu U σ) * t)) ≤ ε * t^2)
    (hVpos : 0 < V)
    (hV : (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (GG c ξ (uu U σ) / vs ξ (uu U σ)) ≤
      V / uu U σ * (K0 c ξ (uu U σ) ε - Real.sqrt (2*ξ))) :
    gaussProb {g : Space d | ∀ y ∈ Yx, ⟪g, y⟫ ≤ (Real.sqrt 3 - ξ)*t - V*t} ≤
      Real.exp (-((D+σ)*t^2)/2) := by
  set u := uu U σ with hudef
  have hu : 0 < u := uu_pos hσ0
  have hu2 : u^2 = U^2 + σ := uu_sq hσ0
  set ς := vs ξ u with hςdef
  have hς : 0 < ς := vs_pos hξ1 hu
  have hςu : ς * u = Real.sqrt 3 - ξ := by rw [hςdef]; unfold vs; field_simp
  have hG : 0 < GG c ξ u := lt_of_lt_of_le (by positivity) (GG_lower hc hξ0.le hξ1 hσ0 hU)
  set s := ς * t with hsdef
  set T := tau c ξ u * t with hTdef
  set κ := K0 c ξ u ε * t with hκdef
  set β₀ := Real.sqrt (2*ξ) * t with hβdef
  set z := Real.sqrt (D+σ) * t with hzdef
  set L := V * t / u with hLdef
  have hs : 0 < s := mul_pos hς ht
  have hTs : T - s = GG c ξ u / ς * t := by
    rw [hTdef, hsdef, ← sub_mul, tau_sub_vs hς]
  have hsT : s < T := by
    have : 0 < GG c ξ u / ς * t := by positivity
    linarith
  have hL : 0 < L := by positivity
  -- norms
  have hYn : ∀ y ∈ Yx, ‖y‖ ≤ u := by
    intro y hy
    have h1 := hcovs y hy
    have h2 : |U| + ξ ≤ u := by
      rw [hudef]; unfold uu
      apply Real.le_sqrt_of_sq_le
      have : |U|^2 = U^2 := sq_abs U
      nlinarith [abs_nonneg U]
    have : U ≤ |U| := le_abs_self U
    linarith
  -- K0 positive, argument nonneg
  have hK0 : 0 < K0 c ξ u ε := by
    by_contra h; push Not at h
    have : K0 c ξ u ε * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h ht.le
    linarith
  have harg : 0 ≤ 2 * RR c ξ * GG c ξ u / ς^2 - ε := by
    by_contra h; push Not at h
    have : K0 c ξ u ε = 0 := by unfold K0; exact Real.sqrt_eq_zero'.2 h.le
    linarith
  have hκsq : κ^2 = T^2 - 2 * RR c ξ * t^2 - ε * t^2 := by
    rw [hκdef, hTdef, mul_pow, mul_pow, K0_sq_identity hς harg]; ring
  have hκ1 : 1 ≤ κ := hK
  have hκT : κ ≤ T := by
    have hR : 0 ≤ RR c ξ := by unfold RR; positivity
    have hT0 : 0 ≤ T := by linarith
    have h2 : κ^2 ≤ T^2 := by
      have : 0 ≤ 2 * RR c ξ * t^2 + ε * t^2 := by positivity
      rw [hκsq]; linarith
    exact (pow_le_pow_iff_left₀ (by linarith) hT0 (by norm_num : (2:ℕ) ≠ 0)).1 h2
  have hT0 : 0 < T := by linarith
  set q := Real.exp (-(ξ*t^2)) with hqdef
  have hq : 0 < q := Real.exp_pos _
  have hp : q ≤ gaussProb {g : Space d | ∃ y ∈ Yx, s * u < ⟪g, y⟫} := by
    have h1 : q ≤ Real.exp (-fY) := Real.exp_le_exp.2 (by linarith)
    refine h1.trans (hcov.trans ?_)
    unfold gaussProb
    refine measureReal_mono ?_
    rintro g ⟨y, hy, hgy⟩
    refine ⟨y, hy, ?_⟩
    have : s * u = (Real.sqrt 3 - ξ) * t := by rw [hsdef, mul_right_comm, hςu]
    rw [this]
    have e : (Real.sqrt 3 - ξ) * t = Real.sqrt 3 * t - ξ * t := by ring
    rw [e]; exact lt_of_lt_of_le (by linarith only [heY]) hgy
  have hβpos : 0 < β₀ := by positivity
  have hβ : 1 - q ≤ Phi β₀ := by
    have h1 := (fact_2_3 β₀ hβpos).2
    have h2 : β₀^2 = 2*ξ*t^2 := by
      rw [hβdef, mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : Phi β₀ = 1 - PhiTail β₀ := by unfold PhiTail; ring
    rw [h3, hqdef]
    have : Real.exp (-β₀^2/2) = Real.exp (-(ξ*t^2)) := by rw [h2]; ring_nf
    linarith
  have hδ : (Yx.card : ℝ) * PhiTail T ≤ PhiTail κ := by
    rcases Nat.eq_zero_or_pos Yx.card with hN | hN
    · rw [hN]; simp only [Nat.cast_zero, zero_mul]; exact (PhiTail_pos κ).le
    have hNr : (0:ℝ) < Yx.card := by exact_mod_cast hN
    have hN1 : (Yx.card : ℝ) ≤ Real.exp (RR c ξ * t^2) := by
      rw [← Real.exp_log hNr]
      apply Real.exp_le_exp.2
      unfold RR; nlinarith
    have hT1 := (fact_2_3 T hT0).2
    have hκ2 := (fact_2_3 κ (by linarith)).1
    have hκfrac : 1 / (2*κ) ≤ κ / (1 + κ^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hlog : 2*Real.sqrt (2*Real.pi) * T ≤ Real.exp (ε*t^2/2) := by
      have hpos : 0 < 2*Real.sqrt (2*Real.pi) * T := by positivity
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.2
      rw [hTdef]; linarith
    have hsq : 0 < Real.sqrt (2*Real.pi) := by positivity
    have hexp : Real.exp (RR c ξ * t^2) * Real.exp (-T^2/2) =
        Real.exp (-κ^2/2) * Real.exp (-(ε*t^2/2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hκsq]; ring
    have hk3 : Real.exp (-(ε*t^2/2)) ≤ 1 / (2*Real.sqrt (2*Real.pi) * T) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hlog
    calc (Yx.card : ℝ) * PhiTail T ≤ Real.exp (RR c ξ * t^2) * Real.exp (-T^2/2) :=
          mul_le_mul hN1 hT1 (PhiTail_pos T).le (Real.exp_pos _).le
      _ = Real.exp (-κ^2/2) * Real.exp (-(ε*t^2/2)) := hexp
      _ ≤ Real.exp (-κ^2/2) * (1 / (2*Real.sqrt (2*Real.pi) * T)) :=
          mul_le_mul_of_nonneg_left hk3 (Real.exp_pos _).le
      _ ≤ Real.exp (-κ^2/2) * (1 / (2*Real.sqrt (2*Real.pi) * κ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 1 / (2*κ) * (1 / Real.sqrt (2*Real.pi)) * Real.exp (-κ^2/2) := by
          field_simp
      _ ≤ κ / (1 + κ^2) * (1 / Real.sqrt (2*Real.pi)) * Real.exp (-κ^2/2) := by
          gcongr
      _ ≤ PhiTail κ := hκ2
  have hz : (1 + L / (T - s)) * β₀ - L / (T - s) * κ ≤ -z := by
    have hTs0 : 0 < T - s := by linarith
    have key : (z + β₀) * (T - s) ≤ L * (κ - β₀) := by
      have := mul_le_mul_of_nonneg_right hV (by positivity : (0:ℝ) ≤ t^2)
      rw [hzdef, hβdef, hTs, hLdef, hκdef]
      have e1 : (Real.sqrt (D + σ) * t + Real.sqrt (2 * ξ) * t) * (GG c ξ u / ς * t) =
          (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (GG c ξ u / ς) * t^2 := by ring
      have e2 : V * t / u * (K0 c ξ u ε * t - Real.sqrt (2 * ξ) * t) =
          V / u * (K0 c ξ u ε - Real.sqrt (2*ξ)) * t^2 := by ring
      rw [e1, e2]; exact this
    have h2 : z + β₀ ≤ L / (T - s) * (κ - β₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hTs0]; linarith
    nlinarith
  have hmain := lowerTail_bound Yx u hu hYn s T L q β₀ κ z hs hsT hL hq hp hβpos.le hβ hδ hz
  have hthr : (s - L) * u = (Real.sqrt 3 - ξ) * t - V * t := by
    rw [hsdef, hLdef, sub_mul, mul_right_comm, hςu]; field_simp
  rw [hthr] at hmain
  have hzpos : 0 < z := by
    rw [hzdef]; exact mul_pos (Real.sqrt_pos.2 (by linarith)) ht
  have hz2 := (fact_2_3 z hzpos).2
  have hzsq : z^2 = (D+σ)*t^2 := by rw [hzdef, mul_pow, Real.sq_sqrt (by linarith)]
  rw [hzsq] at hz2
  have : -((D + σ) * t ^ 2) / 2 = -((D+σ)*t^2)/2 := rfl
  linarith
