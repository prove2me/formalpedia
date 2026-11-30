-- Prove2me | solution 1 for LeblSCV.Bergman.sup_le_bergman_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:29:36.688781+00:00
-- url     : https://prove2.me/submissions/a0dd2f8e-143b-41ce-b32f-e040aa94b176

import Mathlib
import Definitions.hex_d0.hex_04.Def_LeblSCV_Bergman_holoRep

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace LeblSCV.Bergman.SupBound

open LeblSCV.Bergman

lemma circle_step {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {r : ℝ}
    (hf : ∀ w ∈ closedBall z r, DifferentiableAt ℂ f w) {w : Fin n → ℂ}
    (hw : w ∈ closedBall (0 : Fin n → ℂ) r) :
    ‖f z‖ₑ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f (z + fun i => circleMap 0 1 θ * w i)‖ₑ := by
  set g : ℂ → ℂ := fun t => f (z + t • w) with hg
  have hmem : ∀ t ∈ closedBall (0 : ℂ) 1, z + t • w ∈ closedBall z r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_closedBall, dist_zero_right] at ht hw
    calc ‖t‖ * ‖w‖ ≤ 1 * r := mul_le_mul ht hw (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hdiff : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro t ht
    have h1 : DifferentiableAt ℂ (fun u : ℂ => z + u • w) t := by fun_prop
    exact ((hf _ (hmem t ht)).comp t h1).differentiableWithinAt
  have hdc : DiffContOnCl ℂ g (ball 0 |1|) := by
    rw [abs_one]
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  have hav := hdc.circleAverage
  have h0 : g 0 = f z := by simp [hg]
  rw [← h0, ← hav, Real.circleAverage_def, enorm_smul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hc : ‖(2 * Real.pi)⁻¹‖ₑ = ENNReal.ofReal ((2 * Real.pi)⁻¹) :=
    Real.enorm_of_nonneg (by positivity)
  rw [hc]
  gcongr
  exact enorm_integral_le_lintegral_enorm _


lemma measurePreserving_rot {n : ℕ} (θ : ℝ) :
    MeasurePreserving (fun w : Fin n → ℂ => fun i => circleMap 0 1 θ * w i) := by
  have h : ∀ i : Fin n, MeasurePreserving (fun x : ℂ => circleMap 0 1 θ * x) := by
    intro i
    have := (rotation (Circle.exp θ)).measurePreserving
    convert this using 2 with x
    simp [circleMap, Circle.coe_exp]
  exact volume_preserving_pi h

lemma norm_rot {n : ℕ} (θ : ℝ) (w : Fin n → ℂ) :
    ‖(fun i => circleMap 0 1 θ * w i)‖ = ‖w‖ := by
  have : (fun i => circleMap 0 1 θ * w i) = circleMap 0 1 θ • w := rfl
  rw [this, norm_smul]
  simp [norm_circleMap_zero]

lemma measurableEmbedding_rot {n : ℕ} (θ : ℝ) :
    MeasurableEmbedding (fun w : Fin n → ℂ => fun i => circleMap 0 1 θ * w i) := by
  have hne : circleMap 0 1 θ ≠ 0 := by simp [circleMap, Complex.exp_ne_zero]
  exact (Homeomorph.piCongrRight fun _ : Fin n => Homeomorph.mulLeft₀ _ hne).measurableEmbedding

/-- Sub-mean-value inequality on a polydisc (sup-norm closed ball), in `ℝ≥0∞`. -/
lemma enorm_mul_volume_le_lintegral {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {r : ℝ}
    (hf : ∀ w ∈ closedBall z r, DifferentiableAt ℂ f w) :
    ‖f z‖ₑ * volume (closedBall (0 : Fin n → ℂ) r) ≤ ∫⁻ v in closedBall z r, ‖f v‖ₑ := by
  set P := closedBall (0 : Fin n → ℂ) r with hP
  set c := ENNReal.ofReal ((2 * Real.pi)⁻¹) with hc
  set F : (Fin n → ℂ) → ℝ → ℝ≥0∞ := fun w θ => ‖f (z + fun i => circleMap 0 1 θ * w i)‖ₑ with hF
  have hfc : ContinuousOn f (closedBall z r) := fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have hmeas : AEMeasurable (Function.uncurry F)
      ((volume.restrict P).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.aemeasurable _ (measurableSet_closedBall.prod measurableSet_Ioc)
    have hm : Continuous (fun p : (Fin n → ℂ) × ℝ => z + fun i => circleMap 0 1 p.2 * p.1 i) := by
      fun_prop
    have hmaps : MapsTo (fun p : (Fin n → ℂ) × ℝ => z + fun i => circleMap 0 1 p.2 * p.1 i)
        (P ×ˢ Ioc 0 (2 * Real.pi)) (closedBall z r) := by
      rintro ⟨w, θ⟩ ⟨hw, -⟩
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_rot]
      simpa [hP, mem_closedBall, dist_zero_right] using hw
    exact continuous_enorm.comp_continuousOn (hfc.comp hm.continuousOn hmaps)
  have hrot : ∀ θ : ℝ, ∫⁻ w in P, F w θ = ∫⁻ w in P, ‖f (z + w)‖ₑ := by
    intro θ
    have h1 := (measurePreserving_rot (n := n) θ).setLIntegral_comp_preimage_emb
      (measurableEmbedding_rot θ) (fun v => ‖f (z + v)‖ₑ) P
    have h2 : (fun w : Fin n → ℂ => fun i => circleMap 0 1 θ * w i) ⁻¹' P = P := by
      ext w; simp [hP, mem_closedBall, dist_zero_right, norm_rot]
    rw [h2] at h1
    exact h1
  have htrans : ∫⁻ w in P, ‖f (z + w)‖ₑ = ∫⁻ v in closedBall z r, ‖f v‖ₑ := by
    have h1 := (measurePreserving_add_left (volume : Measure (Fin n → ℂ)) z).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding (fun v => ‖f v‖ₑ) (closedBall z r)
    have h2 : (fun w : Fin n → ℂ => z + w) ⁻¹' closedBall z r = P := by
      ext w; simp [hP, mem_closedBall, dist_eq_norm]
    rw [h2] at h1
    exact h1
  calc ‖f z‖ₑ * volume P = ∫⁻ _ in P, ‖f z‖ₑ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in P, c * ∫⁻ θ in Ioc 0 (2 * Real.pi), F w θ :=
        setLIntegral_mono' measurableSet_closedBall (fun w hw => circle_step hf hw)
    _ = c * ∫⁻ w in P, ∫⁻ θ in Ioc 0 (2 * Real.pi), F w θ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = c * ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ w in P, F w θ := by
        rw [lintegral_lintegral_swap hmeas]
    _ = c * ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ w in P, ‖f (z + w)‖ₑ := by
        simp_rw [hrot]
    _ = ∫⁻ w in P, ‖f (z + w)‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm _ (ENNReal.ofReal _), ← mul_assoc, hc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ v in closedBall z r, ‖f v‖ₑ := htrans


lemma volume_closedBall_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (closedBall (0 : Fin n → ℂ) r) :=
  measure_closedBall_pos _ _ hr

lemma volume_closedBall_ne_top {n : ℕ} (r : ℝ) :
    volume (closedBall (0 : Fin n → ℂ) r) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- Point evaluation is bounded by the `L²` norm on any set containing a polydisc around the
point: `|f(z)| · vol(P_r)^{1/2} ≤ ‖f‖_{L²(U)}`. -/
lemma enorm_mul_rpow_le_eLpNorm {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hzU : closedBall z r ⊆ U)
    (hf : ∀ w ∈ closedBall z r, DifferentiableAt ℂ f w) :
    ‖f z‖ₑ * volume (closedBall (0 : Fin n → ℂ) r) ^ (1 / 2 : ℝ) ≤
      eLpNorm f 2 (volume.restrict U) := by
  set V := volume (closedBall (0 : Fin n → ℂ) r) with hV
  have hV0 : V ≠ 0 := (volume_closedBall_pos hr).ne'
  have hVt : V ≠ ⊤ := volume_closedBall_ne_top r
  have hfc : ContinuousOn f (closedBall z r) :=
    fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have hB : volume (closedBall z r) = V := Measure.addHaar_closedBall_center _ _ _
  have h1 := enorm_mul_volume_le_lintegral hf
  have h2 : ∫⁻ v in closedBall z r, ‖f v‖ₑ ≤
      eLpNorm f 2 (volume.restrict U) * V ^ (1 / 2 : ℝ) := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (hfc.aestronglyMeasurable measurableSet_closedBall)).trans ?_
    rw [Measure.restrict_apply_univ, hB]
    norm_num
    gcongr
  have key : ‖f z‖ₑ * V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) ≤
      eLpNorm f 2 (volume.restrict U) * V ^ (1 / 2 : ℝ) := by
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hV0 hVt]
    norm_num
    exact h1.trans h2
  have hpos : V ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hfin : V ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVt
  exact (ENNReal.mul_le_mul_iff_left hpos hfin).1 key

/-- Cauchy estimate for the full derivative of a holomorphic function on `ℂⁿ` (sup norm),
obtained from the one-variable Cauchy estimate in each coordinate direction. -/
lemma norm_fderiv_le_of_closedBall {n : ℕ} {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : ∀ ζ ∈ closedBall w r, DifferentiableAt ℂ f ζ)
    (hM : ∀ ζ ∈ closedBall w r, ‖f ζ‖ ≤ M) :
    ‖fderiv ℂ f w‖ ≤ n * (M / r) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hr.le))
  have hpart : ∀ i : Fin n, ‖fderiv ℂ f w (Pi.single i 1)‖ ≤ M / r := by
    intro i
    set e : Fin n → ℂ := Pi.single i 1 with he
    have hne : ‖e‖ = 1 := by
      rw [he, Pi.norm_single, norm_one]
    have hmem : ∀ t ∈ closedBall (0 : ℂ) r, w + t • e ∈ closedBall w r := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hne, mul_one]
      simpa using ht
    set g : ℂ → ℂ := fun t => f (w + t • e) with hg
    have hgd : ∀ t ∈ closedBall (0 : ℂ) r, HasDerivAt g (fderiv ℂ f (w + t • e) e) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℂ => w + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add w
      exact (hf _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have hdc : DiffContOnCl ℂ g (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
      (fun t ht => hM _ (hmem t (sphere_subset_closedBall ht)))
    have h0 := (hgd 0 (mem_closedBall_self hr.le)).deriv
    simp only [zero_smul, add_zero] at h0
    rwa [h0] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext j; simp [Pi.single_apply]
  calc ‖fderiv ℂ f w v‖ = ‖∑ i, v i • fderiv ℂ f w (Pi.single i 1)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i‖ * (M / r) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hpart i) (norm_nonneg _)
    _ ≤ ∑ _i : Fin n, ‖v‖ * (M / r) := by
        gcongr with i
        exact norm_le_pi_norm v i
    _ = n * (M / r) * ‖v‖ := by
        simp; ring


/-- A locally uniform limit of holomorphic functions on an open subset of `ℂⁿ` is holomorphic. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → (Fin n → ℂ) → ℂ}
    {G : (Fin n → ℂ) → ℂ} (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hconv : TendstoLocallyUniformlyOn F G l U) : DifferentiableOn ℂ G U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set r := R / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrR : r ≤ R := by rw [hr_def]; linarith
  have hK : TendstoUniformlyOn F G l (closedBall x R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hRU (isCompact_closedBall x R)
  have hdiff : ∀ k, ∀ y ∈ closedBall x R, DifferentiableAt ℂ (F k) y := fun k y hy =>
    (hF k y (hRU hy)).differentiableAt (hU.mem_nhds (hRU hy))
  have hsub : ∀ y ∈ ball x r, closedBall y r ⊆ closedBall x R := by
    intro y hy ζ hζ
    rw [mem_closedBall] at hζ ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle ζ y x]
  have hC : UniformCauchySeqOn (fun k => fderiv ℂ (F k)) l (ball x r) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    set δ := ε * r / (n + 1) with hδ_def
    have hδ : 0 < δ := by positivity
    filter_upwards [hK.uniformCauchySeqOn {p | dist p.1 p.2 < δ} (Metric.dist_mem_uniformity hδ)]
      with m hm y hy
    apply hεu
    have hd1 : ∀ ζ ∈ closedBall y r, DifferentiableAt ℂ (fun ζ => F m.1 ζ - F m.2 ζ) ζ :=
      fun ζ hζ => (hdiff _ _ (hsub y hy hζ)).sub (hdiff _ _ (hsub y hy hζ))
    rw [dist_eq_norm, ← fderiv_sub (hdiff _ _ (hsub y hy (mem_closedBall_self hr.le)))
      (hdiff _ _ (hsub y hy (mem_closedBall_self hr.le)))]
    calc ‖fderiv ℂ (fun ζ => F m.1 ζ - F m.2 ζ) y‖ ≤ n * (δ / r) :=
          norm_fderiv_le_of_closedBall hr hd1 (fun ζ hζ => by
            have := hm ζ (hsub y hy hζ)
            rw [dist_eq_norm] at this
            exact this.le)
      _ < ε := by
          have h1 : δ / r = ε / (n + 1) := by
            rw [hδ_def, div_div, mul_comm ((n:ℝ) + 1) r, ← div_div, mul_div_cancel_right₀ _ hr.ne']
          rw [h1, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  have hpt : ∀ y ∈ ball x r, ∃ L, Tendsto (fun k => fderiv ℂ (F k) y) l (𝓝 L) :=
    fun y hy => CompleteSpace.complete (hC.cauchy_map hy)
  choose! G' hG' using hpt
  have hT := hC.tendstoUniformlyOn_of_tendsto hG'
  have hFG : ∀ y ∈ ball x r, Tendsto (fun k => F k y) l (𝓝 (G y)) := fun y hy =>
    hK.tendsto_at (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR) hy)
  have := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hT
    (fun k y hy => (hdiff k y (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hrR) hy)).hasFDerivAt) hFG (mem_ball_self hr)
  exact this.differentiableAt.differentiableWithinAt

variable {n : ℕ} {U : Set (Fin n → ℂ)}

lemma holoRep_spec (F : bergmanSpace U) :
    DifferentiableOn ℂ (holoRep U F) U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] holoRep U F := by
  have h : ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g := F.2
  unfold holoRep
  rw [dif_pos h]
  exact h.choose_spec

/-- The constant `vol(P_r)^{1/2}` (as a positive real). -/
noncomputable def ballConst (n : ℕ) (r : ℝ) : ℝ :=
  (volume (closedBall (0 : Fin n → ℂ) r)).toReal ^ (1 / 2 : ℝ)

lemma ballConst_pos {r : ℝ} (hr : 0 < r) : 0 < ballConst n r := by
  unfold ballConst
  apply Real.rpow_pos_of_pos
  exact ENNReal.toReal_pos (volume_closedBall_pos hr).ne' (volume_closedBall_ne_top r)

/-- Pointwise bound for any holomorphic representative of an `L²(U)` class. -/
lemma norm_le_of_ae_eq (hU : IsOpen U) {F : Lp ℂ 2 (volume.restrict U)} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g U) (hFg : (F : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g)
    {z : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hzU : closedBall z r ⊆ U) :
    ‖g z‖ * ballConst n r ≤ ‖F‖ := by
  have hdiff : ∀ w ∈ closedBall z r, DifferentiableAt ℂ g w := fun w hw =>
    (hg w (hzU hw)).differentiableAt (hU.mem_nhds (hzU hw))
  have h := enorm_mul_rpow_le_eLpNorm hr hzU hdiff
  rw [← eLpNorm_congr_ae hFg] at h
  have h2 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) h
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm] at h2


lemma exists_bound_on_compact (hU : IsOpen U) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Lp ℂ 2 (volume.restrict U)) (g : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ g U → (F : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g →
      ∀ z ∈ K, ‖g z‖ ≤ C * ‖F‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hc := ballConst_pos (n := n) hr
  refine ⟨(ballConst n r)⁻¹, inv_nonneg.2 hc.le, fun F g hg hFg z hz => ?_⟩
  have h := norm_le_of_ae_eq hU hg hFg hr ((closedBall_subset_cthickening hz r).trans hrU)
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  exact h

theorem isClosed_bergmanSpace (hU : IsOpen U) :
    IsClosed ((bergmanSpace U : Submodule ℂ (Lp ℂ 2 (volume.restrict U))) :
      Set (Lp ℂ 2 (volume.restrict U))) := by
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨x, hxmem, hxlim⟩ := mem_closure_iff_seq_limit.1 hF
  have hx : ∀ k, ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      ((x k : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g :=
    fun k => hxmem k
  choose g hgd hgae using hx
  have hcs : CauchySeq x := hxlim.cauchySeq
  have hUC : ∀ K, IsCompact K → K ⊆ U → UniformCauchySeqOn g atTop K := by
    intro K hK hKU
    obtain ⟨C, hC0, hC⟩ := exists_bound_on_compact hU hK hKU
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcs (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm k hk z hz => ?_⟩
    have h1 := hC (x m - x k) (g m - g k) ((hgd m).sub (hgd k))
      ((Lp.coeFn_sub _ _).trans ((hgae m).sub (hgae k))) z hz
    rw [dist_eq_norm]
    calc ‖g m z - g k z‖ ≤ C * ‖x m - x k‖ := h1
      _ ≤ C * (ε / (C + 1)) := by
          gcongr
          rw [← dist_eq_norm]
          exact (hN m hm k hk).le
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  have hpt : ∀ z ∈ U, ∃ L, Tendsto (fun k => g k z) atTop (𝓝 L) := fun z hz =>
    CompleteSpace.complete
      ((hUC {z} isCompact_singleton (singleton_subset_iff.2 hz)).cauchy_map (mem_singleton z))
  choose! G hG using hpt
  have hloc : TendstoLocallyUniformlyOn g G atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK =>
      (hUC K hK hKU).tendstoUniformlyOn_of_tendsto (fun z hz => hG z (hKU hz))
  have hGd := differentiableOn_of_tendstoLocallyUniformlyOn hU hgd hloc
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hxlim).exists_seq_tendsto_ae
  refine ⟨G, hGd, ?_⟩
  have hall : ∀ᵐ y ∂(volume.restrict U), ∀ k,
      ((x k : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) y = g k y := ae_all_iff.2 hgae
  have hU' : ∀ᵐ y ∂(volume.restrict U), y ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hns, hall, hU'] with y h1 h2 h3
  have h4 : Tendsto (fun i => g (ns i) y) atTop (𝓝 (G y)) :=
    (hG y h3).comp hns_mono.tendsto_atTop
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 h4

theorem completeSpace_bergmanSpace_of_isOpen (hU : IsOpen U) : CompleteSpace (bergmanSpace U) :=
  (isClosed_bergmanSpace hU).completeSpace_coe

theorem sup_le_bergman_norm' (hU_open : IsOpen U) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    (∃ C : ℝ, ∀ f : bergmanSpace U, ∀ z ∈ K, ‖holoRep U f z‖ ≤ C * ‖f‖) ∧
      CompleteSpace (bergmanSpace U) := by
  obtain ⟨C, -, hC⟩ := exists_bound_on_compact hU_open hK hKU
  exact ⟨⟨C, fun f z hz => hC f _ (holoRep_spec f).1 (holoRep_spec f).2 z hz⟩,
    completeSpace_bergmanSpace_of_isOpen hU_open⟩

end LeblSCV.Bergman.SupBound

open MeasureTheory LeblSCV.Bergman

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ C : ℝ, ∀ f : bergmanSpace U, ∀ z ∈ K, ‖holoRep U f z‖ ≤ C * ‖f‖) ∧
      CompleteSpace (bergmanSpace U) :=
  LeblSCV.Bergman.SupBound.sup_le_bergman_norm' hU_open hK hKU
