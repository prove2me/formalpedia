-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T15:56:27.885514+00:00
-- url     : https://prove2.me/submissions/045fb258-53d3-421f-9466-e1aa3102cf6e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_0d.hex_4f.Thm_FiniteEnergyPlane_exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn
import Theorems.hex_66.hex_ec.Thm_FiniteEnergyPlane_exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

/-- Fatou for tangential difference quotients of a function differentiable on an open set. -/
theorem HDK_eLpNorm_fderiv_one_le_of_diffQuot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ≥0∞) (g : ℂ → E) (hgm : StronglyMeasurable g) (V : Set ℂ)
    (hV : IsOpen V) (hg : ∀ z ∈ V, DifferentiableAt ℝ g z) (δ C : ℝ) (hδ : 0 < δ)
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (g (z + h) - g z)) q (volume.restrict V) ≤ ENNReal.ofReal C) :
    eLpNorm (fun z => fderiv ℝ g z 1) q (volume.restrict V) ≤ ENNReal.ofReal C := by
  set hn : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2) with hhn
  have hn0 : ∀ n, hn n ≠ 0 := fun n => by
    simp only [hhn]; exact div_ne_zero hδ.ne' (by positivity)
  have hnδ : ∀ n, |hn n| < δ := fun n => by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [abs_of_pos (div_pos hδ h2), div_lt_iff₀ h2]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnt : Tendsto hn atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => hn0 n)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hmeas : ∀ n, AEStronglyMeasurable (fun z => (hn n)⁻¹ • (g (z + hn n) - g z))
      (volume.restrict V) := fun n =>
    (((hgm.comp_measurable (measurable_add_const _)).sub hgm).const_smul _).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂(volume.restrict V),
      Tendsto (fun n => (hn n)⁻¹ • (g (z + hn n) - g z)) atTop (𝓝 (fderiv ℝ g z 1)) := by
    refine ae_restrict_of_forall_mem hV.measurableSet fun z hz => ?_
    have hd : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have hd2 : HasDerivAt (g ∘ fun t : ℝ => z + (t : ℂ)) (fderiv ℝ g z 1) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hg z hz).hasFDerivAt hd (by simp)
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd2).comp hnt
    simpa [Function.comp_def] using ht
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hC _ (hn0 n) (hnδ n))

/-- A real-linear map on `ℂ` is bounded by its values on `1` and `i`. -/
theorem HDK_norm_le_one_add_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℂ →L[ℝ] F) : ‖A‖ ≤ ‖A 1‖ + ‖A Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  have h1 := Complex.abs_re_le_norm v
  have h2 := Complex.abs_im_le_norm v
  calc ‖v.re • A 1 + v.im • A Complex.I‖ ≤ |v.re| * ‖A 1‖ + |v.im| * ‖A Complex.I‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖A 1‖ + ‖v‖ * ‖A Complex.I‖ := by gcongr
    _ = (‖A 1‖ + ‖A Complex.I‖) * ‖v.re • (1 : ℂ) + v.im • Complex.I‖ := by
        rw [← hv]; ring

theorem exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn_glue {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (e : ℂ) (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) < ⊤ := by
  borelize E
  obtain ⟨δQ, hδQ, C, hC⟩ := exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn p hp
    J O hJ L ρ u hc hs hhol hmaps hbdry hL hLp x₀ hx₀
  set δ : ℝ := min δQ ((ρ - |x₀|) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδQ (by linarith)
  refine ⟨δ, hδ, ?_⟩
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hD₀
  set D : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} with hD
  set V : Set ℂ := ball (x₀ : ℂ) δ ∩ H with hV
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hVo : IsOpen V := isOpen_ball.inter hHo
  have hD₀o : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hnorm : ∀ z ∈ closedBall (x₀ : ℂ) δ, ‖z‖ < ρ := fun z hz => by
    have h1 : ‖z‖ ≤ ‖z - x₀‖ + ‖(x₀ : ℂ)‖ := by
      simpa using norm_add_le (z - x₀) (x₀ : ℂ)
    have h2 : ‖z - x₀‖ ≤ δ := by simpa [dist_eq_norm] using hz
    have h3 : δ ≤ (ρ - |x₀|) / 2 := min_le_right _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hVD : V ⊆ D₀ := fun z hz => ⟨hnorm z (ball_subset_closedBall hz.1), hz.2⟩
  have hVQ : V ⊆ ball (x₀ : ℂ) δQ ∩ H := fun z hz =>
    ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  -- smoothness on the open half-disk
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) D₀ :=
    hs.fderiv_of_isOpen hD₀o (WithTop.coe_le_coe.2 le_top)
  have hgw : ∀ w : ℂ, ContDiffOn ℝ 1 (fun z => fderiv ℝ u z w) D₀ := fun w =>
    h1.clm_apply contDiffOn_const
  have hgwd : ∀ w : ℂ, ∀ z ∈ D₀, DifferentiableAt ℝ (fun y => fderiv ℝ u y w) z := fun w z hz =>
    ((hgw w).differentiableOn one_ne_zero z hz).differentiableAt (hD₀o.mem_nhds hz)
  have hgwc : ∀ w : ℂ, ContinuousOn (fderiv ℝ (fun z => fderiv ℝ u z w)) D₀ := fun w =>
    (hgw w).continuousOn_fderiv_of_isOpen hD₀o le_rfl
  have hVm : MeasurableSet V := hVo.measurableSet
  -- Fatou: tangential second derivatives
  have hF : ∀ w : ℂ, (w = 1 ∨ w = Complex.I) →
      MemLp (fun z => fderiv ℝ (fun y => fderiv ℝ u y w) z 1) q (volume.restrict V) := by
    intro w hw
    refine ⟨(((hgwc w).mono hVD).clm_apply continuousOn_const).aestronglyMeasurable hVm,
      lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top⟩
    refine HDK_eLpNorm_fderiv_one_le_of_diffQuot q (fun y => fderiv ℝ u y w)
      (measurable_fderiv_apply_const ℝ u w).stronglyMeasurable V hVo
      (fun z hz => hgwd w z (hVD hz)) δQ C hδQ fun h hh0 hhδ => ?_
    have hb := hC h hh0 hhδ
    refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hVQ le_rfl)) ?_
    rcases hw with rfl | rfl
    · exact hb.trans' le_self_add
    · exact hb.trans' le_add_self
  -- symmetry of second derivatives
  have hsym : ∀ z ∈ D₀, fderiv ℝ (fun y => fderiv ℝ u y 1) z Complex.I =
      fderiv ℝ (fun y => fderiv ℝ u y Complex.I) z 1 := by
    intro z hz
    have hca : ContDiffAt ℝ ∞ u z := hs.contDiffAt (hD₀o.mem_nhds hz)
    have hsy := hca.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      first
        | exact WithTop.coe_le_coe.2 le_top
        | exact_mod_cast le_top
        | decide) 1 Complex.I
    have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (h1.differentiableOn one_ne_zero z hz).differentiableAt (hD₀o.mem_nhds hz)
    have hw : ∀ w : ℂ, fderiv ℝ (fun y => fderiv ℝ u y w) z = (fderiv ℝ (fderiv ℝ u) z).flip w := by
      intro w
      rw [fderiv_clm_apply hdf (differentiableAt_const w)]
      simp
    rw [hw, hw]
    simpa using hsy.symm
  -- `D ∂ₛu ∈ L^p(V)`
  have hDg₁ : MemLp (fderiv ℝ (fun y => fderiv ℝ u y 1)) q (volume.restrict V) := by
    have hb := (hF 1 (Or.inl rfl)).norm.add (hF Complex.I (Or.inr rfl)).norm
    refine hb.of_le (((hgwc 1).mono hVD).aestronglyMeasurable hVm) ?_
    refine ae_restrict_of_forall_mem hVm fun z hz => ?_
    have h := HDK_norm_le_one_add_I (fderiv ℝ (fun y => fderiv ℝ u y 1) z)
    rw [hsym z (hVD hz)] at h
    exact h.trans (Real.le_norm_self _)
  -- `Du ∈ L^p(V)`
  have hDu : MemLp (fderiv ℝ u) q (volume.restrict V) :=
    ⟨(h1.continuousOn.mono hVD).aestronglyMeasurable hVm,
      lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hVD le_rfl)) hLp⟩
  -- sup bound of `∂ₛu` on `V`
  obtain ⟨M, hM⟩ := exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top p hp (x₀ : ℂ) δ hδ
    (fun y => fderiv ℝ u y 1) ((hgw 1).mono hVD)
    (lt_of_le_of_lt (eLpNorm_mono fun z => by
        simpa using (fderiv ℝ u z).le_opNorm (1 : ℂ)) hDu.eLpNorm_lt_top)
    hDg₁.eLpNorm_lt_top
  -- bounds for `J` and `DJ` along `u`
  set K : Set ℂ := closedBall (x₀ : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKD : K ⊆ D := fun z hz => ⟨hnorm z hz.1, hz.2⟩
  have huK : IsCompact (u '' K) := hKc.image_of_continuousOn (hc.mono hKD)
  have huO : u '' K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩; exact hmaps (hKD hz)
  have hJc : ContinuousOn J O := hJ.2.1.continuousOn
  have hDJc : ContinuousOn (fderiv ℝ J) O :=
    hJ.2.1.continuousOn_fderiv_of_isOpen hJ.1 (by simp)
  obtain ⟨K₀, hK₀⟩ := huK.exists_bound_of_continuousOn (hJc.mono huO)
  obtain ⟨K₁, hK₁⟩ := huK.exists_bound_of_continuousOn (f := fderiv ℝ J) (hDJc.mono huO)
  have hVK : ∀ z ∈ V, u z ∈ u '' K := fun z hz =>
    ⟨z, ⟨ball_subset_closedBall hz.1, le_of_lt (show (0:ℝ) < z.im from hz.2)⟩, rfl⟩
  -- `∂ₜu = J(u) ∂ₛu` on `D₀`
  have hrel : ∀ z ∈ D₀, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) := by
    intro z hz
    have h0 := (hhol z hz).2
    have hJJ := hJ.2.2 (u z) (hmaps ⟨hz.1, le_of_lt hz.2⟩)
    have hJJv := congrArg (fun T : E →L[ℝ] E => T (fderiv ℝ u z Complex.I)) hJJ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at hJJv
    have h2 := congrArg (J (u z)) h0
    simp only [JHolomorphic.dbarJ, map_add, hJJv, map_zero] at h2
    have : J (u z) (fderiv ℝ u z 1) = fderiv ℝ u z Complex.I := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h2
    exact this.symm
  -- `D ∂ₜu ∈ L^p(V)`
  have hDgI : MemLp (fderiv ℝ (fun y => fderiv ℝ u y Complex.I)) q (volume.restrict V) := by
    have hb := (hDg₁.norm.const_mul (max K₀ 0)).add (hDu.norm.const_mul (max K₁ 0 * max M 0))
    refine hb.of_le (((hgwc Complex.I).mono hVD).aestronglyMeasurable hVm) ?_
    refine ae_restrict_of_forall_mem hVm fun z hz => ?_
    have hzD := hVD hz
    have huO' : u z ∈ O := huO (hVK z hz)
    have hJd : DifferentiableAt ℝ J (u z) :=
      (hJ.2.1.differentiableOn (by simp) _ huO').differentiableAt (hJ.1.mem_nhds huO')
    have hud : DifferentiableAt ℝ u z := (hhol z hzD).1
    have hJud : DifferentiableAt ℝ (fun y => J (u y)) z := hJd.comp z hud
    have heq : fderiv ℝ (fun y => fderiv ℝ u y Complex.I) z =
        fderiv ℝ (fun y => J (u y) (fderiv ℝ u y 1)) z :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hD₀o.mem_nhds hzD) hrel)
    rw [heq, fderiv_clm_apply hJud (hgwd 1 z hzD), fderiv_comp' z hJd hud]
    have e1 : ‖J (u z)‖ ≤ max K₀ 0 := (hK₀ _ (hVK z hz)).trans (le_max_left _ _)
    have e2 : ‖fderiv ℝ J (u z)‖ ≤ max K₁ 0 := (hK₁ _ (hVK z hz)).trans (le_max_left _ _)
    have e3 : ‖fderiv ℝ u z 1‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
    have hn0 : 0 ≤ max K₀ 0 * ‖fderiv ℝ (fun y => fderiv ℝ u y 1) z‖ +
        max K₁ 0 * max M 0 * ‖fderiv ℝ u z‖ := by positivity
    refine le_trans (b := max K₀ 0 * ‖fderiv ℝ (fun y => fderiv ℝ u y 1) z‖ +
        max K₁ 0 * max M 0 * ‖fderiv ℝ u z‖) ?_ (Real.le_norm_self _)
    refine (norm_add_le _ _).trans ?_
    gcongr
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      calc ‖(fderiv ℝ J (u z)).comp (fderiv ℝ u z)‖ * ‖fderiv ℝ u z 1‖
          ≤ (‖fderiv ℝ J (u z)‖ * ‖fderiv ℝ u z‖) * max M 0 := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (max K₁ 0 * ‖fderiv ℝ u z‖) * max M 0 := by gcongr
        _ = max K₁ 0 * max M 0 * ‖fderiv ℝ u z‖ := by ring
  -- the direction `e`
  have hlin : (fun z => fderiv ℝ u z e) =
      fun z => e.re • fderiv ℝ u z 1 + e.im • fderiv ℝ u z Complex.I := by
    funext z
    have hv : e = e.re • (1 : ℂ) + e.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have hfin : MemLp (fun z => e.re • fderiv ℝ (fun y => fderiv ℝ u y 1) z +
      e.im • fderiv ℝ (fun y => fderiv ℝ u y Complex.I) z) q (volume.restrict V) :=
    (hDg₁.const_smul e.re).add (hDgI.const_smul e.im)
  refine (hfin.ae_eq ?_).eLpNorm_lt_top
  refine ae_restrict_of_forall_mem hVm fun z hz => ?_
  have hzD := hVD hz
  rw [hlin]
  exact (((hgwd 1 z hzD).hasFDerivAt.const_smul e.re).add
    ((hgwd Complex.I z hzD).hasFDerivAt.const_smul e.im)).fderiv.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (e : ℂ) (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) < ⊤ :=
  FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn_glue p hp J O hJ L ρ u hc hs hhol hmaps hbdry hL hLp e x₀ hx₀
