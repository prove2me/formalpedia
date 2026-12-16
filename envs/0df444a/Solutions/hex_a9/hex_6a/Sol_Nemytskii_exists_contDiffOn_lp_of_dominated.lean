-- Prove2me | solution 1 for Nemytskii.exists_contDiffOn_lp_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:32:10.292864+00:00
-- url     : https://prove2.me/submissions/4071cafc-f3b1-47c2-92bd-212ecf3a3304

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

namespace EDP

/-- Pointwise consequences of a `C²` bound on an open convex set. -/
lemma pointwise {Λ F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Λ → F} {U : Set Λ} (hU : IsOpen U)
    (hc : Convex ℝ U) {G : ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hb : ∀ p ∈ U, ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k φ p‖ ≤ G) :
    (∀ p ∈ U, ‖φ p‖ ≤ G) ∧ (∀ p ∈ U, HasFDerivAt φ (fderiv ℝ φ p) p) ∧
      (∀ p ∈ U, ‖fderiv ℝ φ p‖ ≤ G) ∧
      (∀ p ∈ U, ∀ p' ∈ U, ‖fderiv ℝ φ p' - fderiv ℝ φ p‖ ≤ G * ‖p' - p‖) ∧
      (∀ p ∈ U, ∀ p' ∈ U, ‖φ p' - φ p - fderiv ℝ φ p (p' - p)‖ ≤ G * ‖p' - p‖ ^ 2) := by
  have h0 : ∀ p ∈ U, ‖φ p‖ ≤ G := fun p hp => by
    simpa [norm_iteratedFDeriv_zero] using hb p hp 0 (by norm_num)
  have hdiff : ∀ p ∈ U, HasFDerivAt φ (fderiv ℝ φ p) p := fun p hp =>
    ((hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have h1 : ∀ p ∈ U, ‖fderiv ℝ φ p‖ ≤ G := fun p hp => by
    simpa [norm_iteratedFDeriv_one] using hb p hp 1 (by norm_num)
  have hφ' : ContDiffOn ℝ 1 (fderiv ℝ φ) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).1 hφ).2.2
  have hdiff2 : ∀ p ∈ U, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) p) p := fun p hp =>
    ((hφ'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have h2 : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ φ) p‖ ≤ G := fun p hp => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb p hp 2 le_rfl
  have hlip : ∀ p ∈ U, ∀ p' ∈ U, ‖fderiv ℝ φ p' - fderiv ℝ φ p‖ ≤ G * ‖p' - p‖ :=
    fun p hp p' hp' => hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hdiff2 x hx).hasFDerivWithinAt) h2 hp hp'
  refine ⟨h0, hdiff, h1, hlip, fun p hp p' hp' => ?_⟩
  set s := segment ℝ p p'
  have hsU : s ⊆ U := hc.segment_subset hp hp'
  have hψ : ∀ x ∈ s, HasFDerivWithinAt (fun y => φ y - fderiv ℝ φ p y)
      (fderiv ℝ φ x - fderiv ℝ φ p) s x := fun x hx =>
    ((hdiff x (hsU hx)).sub (fderiv ℝ φ p).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ x ∈ s, ‖fderiv ℝ φ x - fderiv ℝ φ p‖ ≤ G * ‖p' - p‖ := fun x hx => by
    have hx' : dist x p ≤ dist p p' := by
      have := segment_subset_closedBall_left p p' hx
      rwa [mem_closedBall] at this
    have hG : 0 ≤ G := (norm_nonneg _).trans (h0 p hp)
    calc ‖fderiv ℝ φ x - fderiv ℝ φ p‖ ≤ G * ‖x - p‖ := hlip p hp x (hsU hx)
      _ ≤ G * ‖p' - p‖ := by
        apply mul_le_mul_of_nonneg_left _ hG
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p' p]
        exact hx'
  have := (convex_segment p p').norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hbd
    (left_mem_segment ℝ p p') (right_mem_segment ℝ p p')
  calc ‖φ p' - φ p - fderiv ℝ φ p (p' - p)‖
      = ‖(φ p' - fderiv ℝ φ p p') - (φ p - fderiv ℝ φ p p)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ G * ‖p' - p‖ * ‖p' - p‖ := this
    _ = G * ‖p' - p‖ ^ 2 := by ring

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_le_of_ae {g : α → ℝ} (hg : MemLp g q μ) {Cg : ℝ}
    (hCg : Cg = (eLpNorm g q μ).toReal) (ψ : Lp F q μ) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ c * g z) : ‖ψ‖ ≤ c * Cg := by
  rw [Lp.norm_def, hCg]
  have h1 : eLpNorm ψ q μ ≤ eLpNorm (c • g) q μ := by
    refine eLpNorm_mono_ae (hb.mono fun z hz => hz.trans ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact le_abs_self _
  rw [eLpNorm_const_smul] at h1
  have hne : ‖c‖ₑ * eLpNorm g q μ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hg.eLpNorm_ne_top
  calc (eLpNorm ψ q μ).toReal ≤ (‖c‖ₑ * eLpNorm g q μ).toReal := ENNReal.toReal_mono hne h1
    _ = c * (eLpNorm g q μ).toReal := by
      rw [ENNReal.toReal_mul]; congr 1; simp [abs_of_nonneg hc]

end EDP

open EDP in
/-- **Dominated `C²` families are `C¹` into `Lq`.** Let `f : Λ → α → F` (normed `Λ`, `F`) be such
that each `f p`, `p ∈ B(p₀, r)`, is a.e. strongly measurable, and for a.e. `z` the map
`p ↦ f p z` is `C²` on `B(p₀, r)` with its value and first two derivatives bounded there by
`g z`, where `g ∈ Lq(μ)`, `1 ≤ q`. Then every `f p`, `p ∈ B(p₀, r)`, lies in `Lq(μ)`, and some
`T : Λ → Lq(μ; F)` is `C¹` on `B(p₀, r)` with `T p = f p` a.e. for `p ∈ B(p₀, r)`. -/
theorem exists_contDiffOn_lp_of_dominated_aux {α : Type} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Λ F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Λ → α → F) (p₀ : Λ) (r : ℝ) (g : α → ℝ)
    (hg : MemLp g q μ) (hmeas : ∀ p ∈ ball p₀ r, AEStronglyMeasurable (f p) μ)
    (hsmooth : ∀ᵐ z ∂μ, ContDiffOn ℝ 2 (fun p => f p z) (ball p₀ r))
    (hbd : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun p => f p z) p‖ ≤ g z) :
    (∀ p ∈ ball p₀ r, MemLp (f p) q μ) ∧
      ∃ T : Λ → Lp F q μ, ContDiffOn ℝ 1 T (ball p₀ r) ∧ ∀ p ∈ ball p₀ r, T p =ᵐ[μ] f p := by
  set U := ball p₀ r with hUdef
  have hU : IsOpen U := isOpen_ball
  have hcU : Convex ℝ U := convex_ball p₀ r
  have hgood := (hsmooth.and hbd).mono fun z hz => pointwise hU hcU hz.1 hz.2
  obtain ⟨Cg, hCgdef⟩ : ∃ C, C = (eLpNorm g q μ).toReal := ⟨_, rfl⟩
  have hCg : 0 ≤ Cg := hCgdef ▸ ENNReal.toReal_nonneg
  -- membership
  have hmem : ∀ p ∈ U, MemLp (f p) q μ := fun p hp =>
    hg.of_le (hmeas p hp) (hgood.mono fun z hz => (hz.1 p hp).trans (le_abs_self _))
  refine ⟨hmem, ?_⟩
  -- the pointwise derivative
  set d : Λ → Λ → α → F := fun p h z => fderiv ℝ (fun p => f p z) p h with hd
  have hdmeas : ∀ p ∈ U, ∀ h : Λ, AEStronglyMeasurable (d p h) μ := by
    intro p hp h
    obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → p + t • h ∈ U := by
      obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU p hp
      refine ⟨η / 2 / (‖h‖ + 1), by positivity, fun t ht => hηU ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖h‖ ≤ η / 2 / (‖h‖ + 1) * (‖h‖ + 1) :=
            mul_le_mul ht (by linarith) (norm_nonneg _) (by positivity)
        _ = η / 2 := by field_simp
        _ < η := by linarith
    set t : ℕ → ℝ := fun n => ε / ((n : ℝ) + 1)
    have ht0 : ∀ n, 0 < t n := fun n => by positivity
    have htle : ∀ n, |t n| ≤ ε := fun n => by
      rw [abs_of_pos (ht0 n)]
      exact div_le_self hε.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have httend : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht0 n).ne'⟩
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      show ε * (1 / ((n : ℝ) + 1)) = ε / ((n : ℝ) + 1)
      rw [mul_one_div]
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n z => (t n)⁻¹ • (f (p + t n • h) z - f p z)) (fun n => ?_) ?_
    · exact ((hmeas _ (hεU _ (htle n))).sub (hmeas p hp)).const_smul _
    · filter_upwards [hgood] with z hz
      have hφ : HasDerivAt (fun s : ℝ => f (p + s • h) z) (d p h z) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => p + s • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add p
        have h2 : HasFDerivAt (fun p => f p z) (fderiv ℝ (fun p => f p z) p)
            (p + (0 : ℝ) • h) := by simpa using hz.2.1 p hp
        exact h2.comp_hasDerivAt (0 : ℝ) h1
      have := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).comp httend
      simpa [Function.comp_def, zero_smul, add_zero] using this
  have hdmem : ∀ p ∈ U, ∀ h : Λ, MemLp (d p h) q μ := fun p hp h =>
    (hg.const_mul ‖h‖).of_le (hdmeas p hp h) (hgood.mono fun z hz => by
      calc ‖d p h z‖ ≤ ‖fderiv ℝ (fun p => f p z) p‖ * ‖h‖ := (fderiv ℝ _ p).le_opNorm h
        _ ≤ g z * ‖h‖ := mul_le_mul_of_nonneg_right (hz.2.2.1 p hp) (norm_nonneg _)
        _ = ‖h‖ * g z := mul_comm _ _
        _ ≤ ‖‖h‖ * g z‖ := le_abs_self _)
  -- the derivative as a continuous linear map into `Lq`
  open Classical in
  let D : Λ → Λ →L[ℝ] Lp F q μ := fun p =>
    if hp : p ∈ U then
      LinearMap.mkContinuous
        { toFun := fun h => (hdmem p hp h).toLp (d p h)
          map_add' := fun h h' => by
            refine Lp.ext ?_
            filter_upwards [(hdmem p hp (h + h')).coeFn_toLp, (hdmem p hp h).coeFn_toLp,
              (hdmem p hp h').coeFn_toLp, Lp.coeFn_add ((hdmem p hp h).toLp (d p h))
                ((hdmem p hp h').toLp (d p h'))] with z h1 h2 h3 h4
            rw [h1, h4, Pi.add_apply, h2, h3]
            simp [d]
          map_smul' := fun a h => by
            refine Lp.ext ?_
            filter_upwards [(hdmem p hp (a • h)).coeFn_toLp, (hdmem p hp h).coeFn_toLp,
              Lp.coeFn_smul a ((hdmem p hp h).toLp (d p h))] with z h1 h2 h3
            rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
            simp [d] }
        Cg fun h => by
          show ‖(hdmem p hp h).toLp (d p h)‖ ≤ Cg * ‖h‖
          refine (norm_le_of_ae hg hCgdef _ ‖h‖ (norm_nonneg _) ?_).trans_eq (mul_comm _ _)
          filter_upwards [(hdmem p hp h).coeFn_toLp, hgood] with z h1 hz
          rw [h1]
          calc ‖d p h z‖ ≤ ‖fderiv ℝ (fun p => f p z) p‖ * ‖h‖ := (fderiv ℝ _ p).le_opNorm h
            _ ≤ g z * ‖h‖ := mul_le_mul_of_nonneg_right (hz.2.2.1 p hp) (norm_nonneg _)
            _ = ‖h‖ * g z := mul_comm _ _
    else 0
  have hDapp : ∀ p ∈ U, ∀ h, D p h =ᵐ[μ] d p h := fun p hp h => by
    simp only [D, dif_pos hp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact (hdmem p hp h).coeFn_toLp
  -- the map
  open Classical in
  let T : Λ → Lp F q μ := fun p => if hp : MemLp (f p) q μ then hp.toLp (f p) else 0
  have hTae : ∀ p ∈ U, T p =ᵐ[μ] f p := fun p hp => by
    simp only [T, dif_pos (hmem p hp)]
    exact (hmem p hp).coeFn_toLp
  -- derivative
  have hderiv : ∀ p ∈ U, HasFDerivAt T (D p) p := by
    intro p hp
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : Λ => ‖h‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id (by norm_num))
    refine Asymptotics.IsBigO.of_bound Cg ?_
    have hnhds : ∀ᶠ h : Λ in 𝓝 0, p + h ∈ U := by
      have : Tendsto (fun h : Λ => p + h) (𝓝 0) (𝓝 p) := by
        simpa using (tendsto_id (x := 𝓝 (0 : Λ))).const_add p
      exact this (hU.mem_nhds hp)
    filter_upwards [hnhds] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (norm_le_of_ae hg hCgdef _ (‖h‖ ^ 2) (by positivity) ?_).trans_eq (mul_comm _ _)
    filter_upwards [hTae _ hh, hTae p hp, hDapp p hp h,
      Lp.coeFn_sub (T (p + h) - T p) (D p h), Lp.coeFn_sub (T (p + h)) (T p), hgood]
      with z h1 h2 h3 h4 h5 hz
    rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h1, h2, h3]
    have := hz.2.2.2.2 p hp (p + h) hh
    simp only [add_sub_cancel_left] at this
    calc _ ≤ g z * ‖h‖ ^ 2 := this
      _ = ‖h‖ ^ 2 * g z := mul_comm _ _
  -- continuity of the derivative
  have hDcont : ContinuousOn D U := by
    have hlip : ∀ p ∈ U, ∀ p' ∈ U, ‖D p' - D p‖ ≤ Cg * ‖p' - p‖ := by
      intro p hp p' hp'
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [ContinuousLinearMap.sub_apply]
      refine (norm_le_of_ae hg hCgdef _ (‖p' - p‖ * ‖h‖) (by positivity) ?_).trans_eq (by ring)
      filter_upwards [hDapp p hp h, hDapp p' hp' h, Lp.coeFn_sub (D p' h) (D p h), hgood]
        with z h1 h2 h3 hz
      rw [h3, Pi.sub_apply, h1, h2]
      simp only [d]
      rw [← ContinuousLinearMap.sub_apply]
      calc _ ≤ ‖fderiv ℝ (fun p => f p z) p' - fderiv ℝ (fun p => f p z) p‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ g z * ‖p' - p‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hz.2.2.2.1 p hp p' hp') (norm_nonneg _)
        _ = ‖p' - p‖ * ‖h‖ * g z := by ring
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (Cg + 1), by positivity, fun p' hp' hdist => ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖D p' - D p‖ ≤ Cg * ‖p' - p‖ := hlip p hp p' hp'
      _ ≤ (Cg + 1) * ‖p' - p‖ := by nlinarith [norm_nonneg (p' - p)]
      _ < (Cg + 1) * (ε / (Cg + 1)) := by
        apply mul_lt_mul_of_pos_left hdist; positivity
      _ = ε := by field_simp
  refine ⟨T, ?_, hTae⟩
  have h1 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  rw [h1, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp => (hderiv p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hDcont.congr fun p hp => (hderiv p hp).fderiv

end Nemytskii

open Nemytskii

theorem solution {α : Type} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Λ F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Λ → α → F) (p₀ : Λ) (r : ℝ) (g : α → ℝ)
    (hg : MemLp g q μ) (hmeas : ∀ p ∈ ball p₀ r, AEStronglyMeasurable (f p) μ)
    (hsmooth : ∀ᵐ z ∂μ, ContDiffOn ℝ 2 (fun p => f p z) (ball p₀ r))
    (hbd : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun p => f p z) p‖ ≤ g z) :
    (∀ p ∈ ball p₀ r, MemLp (f p) q μ) ∧
      ∃ T : Λ → Lp F q μ, ContDiffOn ℝ 1 T (ball p₀ r) ∧ ∀ p ∈ ball p₀ r, T p =ᵐ[μ] f p :=
  exists_contDiffOn_lp_of_dominated_aux f p₀ r g hg hmeas hsmooth hbd
