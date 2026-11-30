-- Prove2me | solution 1 for LeblSCV.Varieties.singular_set_of_hypervariety
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:45:28.101672+00:00
-- url     : https://prove2.me/submissions/5304e5f6-28cd-446e-b141-80d914147b29

import Mathlib
import Definitions.hex_07.hex_06.Def_LeblSCV_Varieties_IsSubvariety
import Definitions.hex_24.hex_09.Def_LeblSCV_Varieties_IsPureCodim
import Definitions.hex_2c.hex_ce.Def_LeblSCV_Varieties_singularPoints
import Definitions.hex_9a.hex_2c.Def_LeblSCV_Varieties_IsDimLE

set_option autoImplicit false

-- ===== Holo =====

/-! Foundations: several-variable holomorphic functions (`DifferentiableOn ℂ` on a
finite-dimensional complex space) are `C^∞` over `ℂ`. -/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace LeblSCV.Dev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy estimate for the full derivative of a function holomorphic near a closed ball. -/
lemma norm_fderiv_le_of_closedBall {f : E → ℂ} {w : E} {ε M : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (closedBall w ε)) (hd : DifferentiableAt ℂ f w)
    (hM : ∀ y ∈ closedBall w ε, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f w‖ ≤ M / ε := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hε.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hε.le) ?_
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set s : ℝ := ‖u‖ with hs
  have hspos : 0 < s := norm_pos_iff.mpr hu
  -- g(ξ) = f (w + ξ • (s⁻¹ • u))
  set u' : E := ((s : ℂ)⁻¹) • u with hu'
  have hu'n : ‖u'‖ = 1 := by
    rw [hu', norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos,
      ← hs, inv_mul_cancel₀ hspos.ne']
  set g : ℂ → ℂ := fun ξ => f (w + ξ • u') with hg
  have hmem : ∀ ξ : ℂ, ‖ξ‖ ≤ ε → w + ξ • u' ∈ closedBall w ε := by
    intro ξ hξ
    rw [mem_closedBall, dist_eq_norm]
    simpa [norm_smul, hu'n] using hξ
  have hgd : DiffContOnCl ℂ g (ball 0 ε) := by
    have : DifferentiableOn ℂ g (closedBall 0 ε) := by
      intro ξ hξ
      have hξ' : ‖ξ‖ ≤ ε := by simpa using hξ
      have h1 : DifferentiableWithinAt ℂ f (closedBall w ε) (w + ξ • u') := hf _ (hmem ξ hξ')
      have h2 : DifferentiableWithinAt ℂ (fun ξ : ℂ => w + ξ • u') (closedBall 0 ε) ξ :=
        ((differentiableAt_id.smul_const u').const_add w).differentiableWithinAt
      exact h1.comp ξ h2 (fun η hη => hmem η (by simpa using hη))
    exact this.diffContOnCl_ball subset_rfl
  have hbound : ∀ ξ ∈ sphere (0 : ℂ) ε, ‖g ξ‖ ≤ M := by
    intro ξ hξ
    exact hM _ (hmem ξ (by simpa using (le_of_eq (mem_sphere_zero_iff_norm.mp hξ))))
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε hgd hbound
  have hgder : HasDerivAt g (fderiv ℂ f w u') 0 := by
    have h2 : HasDerivAt (fun ξ : ℂ => w + ξ • u') u' 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u').const_add w
    have h1 : HasFDerivAt f (fderiv ℂ f w) (w + (0 : ℂ) • u') := by
      simpa using hd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) h2
  rw [hgder.deriv] at hderiv
  have hu_eq : u = (s : ℂ) • u' := by
    rw [hu', smul_smul, mul_inv_cancel₀ (by exact_mod_cast hspos.ne'), one_smul]
  calc ‖fderiv ℂ f w u‖ = ‖(s : ℂ) • fderiv ℂ f w u'‖ := by
        conv_lhs => rw [hu_eq]
        rw [ContinuousLinearMap.map_smul]
    _ = s * ‖fderiv ℂ f w u'‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
    _ ≤ s * (M / ε) := by gcongr
    _ = M / ε * ‖u‖ := by rw [hs]; ring

/-- Differentiation under a circle integral with a uniformly bounded derivative. -/
lemma hasFDerivAt_circleIntegral_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {Φ : E → ℂ → F} {Φ' : E → ℂ → (E →L[ℂ] F)} {z₀ : E} {c : ℂ} {R C : ℝ} {s : Set E}
    (hR : 0 ≤ R) (hs : s ∈ 𝓝 z₀)
    (hcont : ∀ z ∈ s, ContinuousOn (Φ z) (sphere c R))
    (hmeas : AEStronglyMeasurable (fun θ : ℝ => Φ' z₀ (circleMap c R θ)) volume)
    (hdiff : ∀ z ∈ s, ∀ t ∈ sphere c R, HasFDerivAt (fun z => Φ z t) (Φ' z t) z)
    (hbound : ∀ z ∈ s, ∀ t ∈ sphere c R, ‖Φ' z t‖ ≤ C) :
    HasFDerivAt (fun z => ∮ t in C(c, R), Φ z t) (∮ t in C(c, R), Φ' z₀ t) z₀ := by
  have hmem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => circleMap_mem_sphere c hR θ
  have hdc : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I :=
    funext (deriv_circleMap c R)
  have hdcont : Continuous (fun θ : ℝ => circleMap 0 R θ * I) :=
    (continuous_circleMap 0 R).mul continuous_const
  simp only [circleIntegral, hdc]
  have hderiv_norm : ∀ θ : ℝ, ‖circleMap 0 R θ * I‖ = R := by
    intro θ; simp [abs_of_nonneg hR]
  have hcomp : ∀ z ∈ s, Continuous (fun θ : ℝ => Φ z (circleMap c R θ)) := fun z hz =>
    (hcont z hz).comp_continuous (continuous_circleMap c R) hmem
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z θ => (circleMap 0 R θ * I) • Φ' z (circleMap c R θ))
    (bound := fun _ => R * C) hs ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hs] with z hz
    exact (hdcont.smul (hcomp z hz)).aestronglyMeasurable
  · exact (hdcont.smul (hcomp z₀ (mem_of_mem_nhds hs))).intervalIntegrable _ _
  · exact (hdcont.aestronglyMeasurable.smul hmeas).restrict
  · refine Filter.Eventually.of_forall (fun θ _ z hz => ?_)
    rw [norm_smul, hderiv_norm]
    exact mul_le_mul_of_nonneg_left (hbound z hz _ (hmem θ)) hR
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun θ _ z hz => ?_)
    exact (hdiff z hz _ (hmem θ)).const_smul (circleMap 0 R θ * I)

/-- Cauchy formula for a directional derivative. -/
lemma fderiv_apply_eq_circleIntegral {f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z v : E} {r : ℝ} (hr : 0 < r)
    (hzr : ∀ t : ℂ, ‖t‖ ≤ r → z + t • v ∈ U) :
    fderiv ℂ f z v = (2 * π * I : ℂ)⁻¹ • ∮ t in C(0, r), ((t ^ 2)⁻¹ • f (z + t • v)) := by
  set g : ℂ → ℂ := fun t => f (z + t • v) with hg
  set V : Set ℂ := (fun t : ℂ => z + t • v) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hgV : DifferentiableOn ℂ g V := by
    intro t ht
    exact ((hf _ ht).differentiableAt (hU.mem_nhds ht)).comp t
      ((differentiableAt_id.smul_const v).const_add z) |>.differentiableWithinAt
  have hsub : closedBall (0 : ℂ) r ⊆ V := fun t ht => hzr t (by simpa using ht)
  have h1 := Complex.cderiv_eq_deriv hVo hgV hr hsub
  have h0 : z ∈ U := by simpa using hzr 0 (by simp [hr.le])
  have hgder : HasDerivAt g (fderiv ℂ f z v) 0 := by
    have h2 : HasDerivAt (fun ξ : ℂ => z + ξ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using (hf z h0).differentiableAt (hU.mem_nhds h0) |>.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) h2
  rw [← hgder.deriv, ← h1, Complex.cderiv]
  simp [hg]

/-- The directional derivative of a holomorphic function is holomorphic. -/
lemma differentiableOn_fderiv_apply [FiniteDimensional ℂ E] {f : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  intro z₀ hz₀
  obtain ⟨ε3, hε3, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ε : ℝ := ε3 / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hcb : closedBall z₀ (3 * ε) ⊆ U :=
    (closedBall_subset_ball (by rw [hεdef]; linarith)).trans hball
  obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ closedBall z₀ (3 * ε), ‖f y‖ ≤ M := by
    have hc : IsCompact (closedBall z₀ (3 * ε)) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn ((hf.mono hcb).continuousOn)
    exact ⟨M, hM⟩
  set r : ℝ := ε / (‖v‖ + 1) with hrdef
  have hr : 0 < r := by positivity
  have hrv : r * ‖v‖ < ε := by
    rw [hrdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hin : ∀ z ∈ ball z₀ ε, ∀ t : ℂ, ‖t‖ ≤ r → z + t • v ∈ closedBall z₀ (2 * ε) := by
    intro z hz t ht
    rw [mem_closedBall, dist_eq_norm]
    have : ‖t • v‖ ≤ r * ‖v‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have hz' : ‖z - z₀‖ < ε := by rwa [mem_ball, dist_eq_norm] at hz
    calc ‖z + t • v - z₀‖ = ‖(z - z₀) + t • v‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ 2 * ε := by linarith
  have hfd_bound : ∀ w ∈ closedBall z₀ (2 * ε), ‖fderiv ℂ f w‖ ≤ M / ε := by
    intro w hw
    have hsub : closedBall w ε ⊆ closedBall z₀ (3 * ε) := by
      intro y hy
      rw [mem_closedBall] at hy hw ⊢
      linarith [dist_triangle y w z₀]
    have hwU : w ∈ U := hcb (by
      rw [mem_closedBall] at hw ⊢; linarith)
    exact norm_fderiv_le_of_closedBall hε (hf.mono (hsub.trans hcb))
      ((hf w hwU).differentiableAt (hU.mem_nhds hwU)) (fun y hy => hM y (hsub hy))
  have hinU : ∀ z ∈ ball z₀ ε, ∀ t : ℂ, ‖t‖ ≤ r → z + t • v ∈ U := fun z hz t ht =>
    hcb (closedBall_subset_closedBall (by linarith) (hin z hz t ht))
  -- the integral representation
  set Φ : E → ℂ → ℂ := fun z t => (t ^ 2)⁻¹ • f (z + t • v) with hΦ
  set Φ' : E → ℂ → (E →L[ℂ] ℂ) := fun z t => (t ^ 2)⁻¹ • fderiv ℂ f (z + t • v) with hΦ'
  have hrep : ∀ z ∈ ball z₀ ε, fderiv ℂ f z v =
      (2 * π * I : ℂ)⁻¹ • ∮ t in C(0, r), Φ z t := fun z hz =>
    fderiv_apply_eq_circleIntegral hU hf hr (hinU z hz)
  have hsphere : ∀ t ∈ sphere (0 : ℂ) r, ‖t‖ ≤ r := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht; exact ht.le
  have hHF : HasFDerivAt (fun z => ∮ t in C(0, r), Φ z t) (∮ t in C(0, r), Φ' z₀ t) z₀ := by
    refine hasFDerivAt_circleIntegral_param (C := (r ^ 2)⁻¹ * (M / ε)) hr.le
      (ball_mem_nhds z₀ hε) ?_ ?_ ?_ ?_
    · intro z hz
      show ContinuousOn (fun t : ℂ => (t ^ 2)⁻¹ * f (z + t • v)) _
      refine ContinuousOn.mul ?_ ?_
      · refine (continuousOn_id.pow 2).inv₀ ?_
        intro t ht; rw [mem_sphere_zero_iff_norm] at ht
        exact pow_ne_zero 2 (norm_pos_iff.mp (by simp only [id]; rw [ht]; exact hr))
      · refine (hf.mono ?_).continuousOn.comp ?_ (mapsTo_image _ _)
        · rintro _ ⟨t, ht, rfl⟩; exact hinU z hz t (hsphere t ht)
        · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · refine Measurable.aestronglyMeasurable ?_
      show Measurable (fun θ : ℝ => ((circleMap 0 r θ) ^ 2)⁻¹ •
        fderiv ℂ f (z₀ + circleMap 0 r θ • v))
      exact Measurable.smul (((continuous_circleMap 0 r).pow 2).measurable.inv)
        ((measurable_fderiv ℂ f).comp
          (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).measurable)
    · intro z hz t ht
      have hzt : z + t • v ∈ U := hinU z hz t (hsphere t ht)
      have hd := ((hf _ hzt).differentiableAt (hU.mem_nhds hzt)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : E => z + t • v) (ContinuousLinearMap.id ℂ E) z :=
        (hasFDerivAt_id z).add_const _
      exact (hd.comp z h2).const_smul ((t ^ 2)⁻¹)
    · intro z hz t ht
      have ht' : ‖t‖ = r := by rwa [mem_sphere_zero_iff_norm] at ht
      rw [hΦ', norm_smul, norm_inv, norm_pow, ht']
      exact mul_le_mul_of_nonneg_left (hfd_bound _ (hin z hz t ht'.le)) (by positivity)
  have hdiffAt : DifferentiableAt ℂ (fun z => (2 * π * I : ℂ)⁻¹ • ∮ t in C(0, r), Φ z t) z₀ :=
    (hHF.differentiableAt).const_smul ((2 * π * I : ℂ)⁻¹)
  have heq : (fun z => fderiv ℂ f z v) =ᶠ[𝓝 z₀]
      (fun z => (2 * π * I : ℂ)⁻¹ • ∮ t in C(0, r), Φ z t) := by
    filter_upwards [ball_mem_nhds z₀ hε] with z hz using hrep z hz
  exact (hdiffAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-- A holomorphic function on an open subset of a finite-dimensional space is `C^n` for every
`n : ℕ`. -/
lemma contDiffOn_nat_of_differentiableOn [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    (n : ℕ) : ∀ {f : E → ℂ}, DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    intro f hf
    have := contDiffOn_succ_of_fderiv_apply (n := (n : WithTop ℕ∞)) hf (by simp) ?_
    · exact_mod_cast this
    intro y
    have h := ih (differentiableOn_fderiv_apply hU hf y)
    refine h.congr ?_
    intro x hx
    rw [fderivWithin_of_isOpen hU hx]

/-- A holomorphic function on an open subset of a finite-dimensional space is `C^∞`. -/
lemma contDiffOn_infty_of_differentiableOn [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun n => contDiffOn_nat_of_differentiableOn hU n hf

/-- The derivative of a holomorphic function is holomorphic (as a map into the dual). -/
lemma differentiableOn_fderiv [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by
  have h2 : ContDiffOn ℂ 2 f U := contDiffOn_nat_of_differentiableOn hU 2 hf
  have := (h2.fderiv_of_isOpen hU (m := 1) (by norm_num))
  exact this.differentiableOn (by norm_num)

end LeblSCV.Dev

-- ===== ArgPrinciple =====

/-! One-variable argument principle: factorization of the zeros of a holomorphic function on a
closed disc, and the log-derivative integral formula. -/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real

namespace LeblSCV.Dev

/-- The polynomial `∏_{a ∈ Z} (t - a)`. -/
noncomputable def zprod (Z : Multiset ℂ) (t : ℂ) : ℂ := (Z.map (fun a => t - a)).prod

@[simp] lemma zprod_zero (t : ℂ) : zprod 0 t = 1 := by simp [zprod]

@[simp] lemma zprod_cons (a : ℂ) (Z : Multiset ℂ) (t : ℂ) :
    zprod (a ::ₘ Z) t = (t - a) * zprod Z t := by simp [zprod]

lemma zprod_add (Z W : Multiset ℂ) (t : ℂ) : zprod (Z + W) t = zprod Z t * zprod W t := by
  simp [zprod, Multiset.map_add, Multiset.prod_add]

lemma zprod_replicate (k : ℕ) (a t : ℂ) : zprod (Multiset.replicate k a) t = (t - a) ^ k := by
  simp [zprod, Multiset.map_replicate, Multiset.prod_replicate]

lemma zprod_eq_zero_iff {Z : Multiset ℂ} {t : ℂ} : zprod Z t = 0 ↔ t ∈ Z := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a Z ih => simp [ih, sub_eq_zero]

lemma differentiable_zprod (Z : Multiset ℂ) : Differentiable ℂ (zprod Z) := by
  induction Z using Multiset.induction_on with
  | empty =>
    have : zprod 0 = fun _ => 1 := funext zprod_zero
    rw [this]; exact differentiable_const 1
  | cons a Z ih =>
    have : zprod (a ::ₘ Z) = fun t => (t - a) * zprod Z t := funext (zprod_cons a Z)
    rw [this]
    exact (differentiable_id.sub_const a).mul ih

lemma not_eventually_zero_of_sphere {g : ℂ → ℂ} {c : ℂ} {R : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hcb : closedBall c R ⊆ V) (hg : DifferentiableOn ℂ g V)
    (hne : ∀ z ∈ sphere c R, g z ≠ 0) (hR : 0 < R) :
    ∀ a ∈ V, ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
  have hgan : AnalyticOnNhd ℂ g V := hg.analyticOnNhd hV
  have hc0 : c + R ∈ sphere c R := by simp [abs_of_pos hR]
  intro a ha hev
  have := hgan.eqOn_zero_of_preconnected_of_frequently_eq_zero hVc ha
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hne _ hc0 (this (hcb (sphere_subset_closedBall hc0)))

lemma finite_zeros_closedBall {g : ℂ → ℂ} {c : ℂ} {R : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hcb : closedBall c R ⊆ V) (hg : DifferentiableOn ℂ g V)
    (hne : ∀ z ∈ sphere c R, g z ≠ 0) (hR : 0 < R) :
    {z | z ∈ closedBall c R ∧ g z = 0}.Finite := by
  have hgan : AnalyticOnNhd ℂ g V := hg.analyticOnNhd hV
  by_contra hinf
  obtain ⟨a, ha, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall c R) (fun z hz => hz.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] a, g z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun z hz => hz.2
  exact not_eventually_zero_of_sphere hV hVc hcb hg hne hR a (hcb ha)
    ((hgan a (hcb ha)).frequently_zero_iff_eventually_zero.mp hfreq)

/-- **Factorization of zeros on a closed disc.** A holomorphic function on a connected open set
`V ⊇ closedBall c R` with no zeros on the circle `|t - c| = R` is a product
`∏_{a ∈ Z} (t - a) · u(t)` with `Z` a finite multiset of points of the open disc and `u`
holomorphic on `V` and zero-free on the closed disc. -/
lemma exists_zprod_factor {g : ℂ → ℂ} {c : ℂ} {R : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hcb : closedBall c R ⊆ V) (hg : DifferentiableOn ℂ g V)
    (hne : ∀ z ∈ sphere c R, g z ≠ 0) (hR : 0 < R) :
    ∃ (Z : Multiset ℂ) (u : ℂ → ℂ), (∀ a ∈ Z, a ∈ ball c R) ∧ DifferentiableOn ℂ u V ∧
      (∀ z ∈ closedBall c R, u z ≠ 0) ∧ ∀ z ∈ V, g z = zprod Z z * u z := by
  have hfin := finite_zeros_closedBall hV hVc hcb hg hne hR
  suffices H : ∀ S : Finset ℂ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g V →
      (∀ z ∈ sphere c R, g z ≠ 0) → (∀ z ∈ closedBall c R, g z = 0 → z ∈ S) →
      ∃ (Z : Multiset ℂ) (u : ℂ → ℂ), (∀ a ∈ Z, a ∈ ball c R) ∧ DifferentiableOn ℂ u V ∧
        (∀ z ∈ closedBall c R, u z ≠ 0) ∧ ∀ z ∈ V, g z = zprod Z z * u z by
    exact H hfin.toFinset g hg hne (fun z hz hgz => by
      rw [Set.Finite.mem_toFinset]; exact ⟨hz, hgz⟩)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g hg hne hS
    refine ⟨0, g, by simp, hg, fun z hz hgz => by simpa using hS z hz hgz, fun z _ => by simp⟩
  | insert a S haS ih =>
    intro g hg hne hS
    by_cases hga : a ∈ closedBall c R ∧ g a = 0
    swap
    · refine ih g hg hne (fun z hz hgz => ?_)
      have := hS z hz hgz
      rcases Finset.mem_insert.mp this with rfl | h
      · exact absurd ⟨hz, hgz⟩ hga
      · exact h
    obtain ⟨haR, hga0⟩ := hga
    have haV : a ∈ V := hcb haR
    have hgan : AnalyticOnNhd ℂ g V := hg.analyticOnNhd hV
    obtain ⟨k, h, hhan, hha, hev⟩ :=
      (hgan a haV).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
        (not_eventually_zero_of_sphere hV hVc hcb hg hne hR a haV)
    have hab : a ∈ ball c R := by
      rcases (mem_closedBall.mp haR).lt_or_eq with h' | h'
      · exact mem_ball.mpr h'
      · exact absurd hga0 (hne a (mem_sphere.mpr h'))
    set g₁ : ℂ → ℂ := fun t => if t = a then h a else g t / (t - a) ^ k with hg₁
    have hg₁a : g₁ =ᶠ[𝓝 a] h := by
      filter_upwards [hev] with z hz
      by_cases hza : z = a
      · simp [hg₁, hza]
      · simp only [hg₁, hza, if_false, smul_eq_mul] at hz ⊢
        rw [hz, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
    have hg₁d : DifferentiableOn ℂ g₁ V := by
      intro t ht
      by_cases hta : t = a
      · subst hta
        exact (hhan.differentiableAt.congr_of_eventuallyEq hg₁a).differentiableWithinAt
      · have hne' : ∀ᶠ z in 𝓝 t, z ≠ a := isOpen_ne.mem_nhds hta
        have heq : g₁ =ᶠ[𝓝 t] fun z => g z / (z - a) ^ k := by
          filter_upwards [hne'] with z hz
          simp [hg₁, hz]
        have hd : DifferentiableAt ℂ (fun z => g z / (z - a) ^ k) t :=
          ((hg t ht).differentiableAt (hV.mem_nhds ht)).div
            ((differentiableAt_id.sub_const a).pow k) (pow_ne_zero _ (sub_ne_zero.mpr hta))
        exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
    have hgeq : ∀ z ∈ V, g z = (z - a) ^ k * g₁ z := by
      intro z hz
      by_cases hza : z = a
      · subst hza
        have := hev.self_of_nhds
        simpa [hg₁, smul_eq_mul] using this
      · simp only [hg₁, hza, if_false]
        rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
    have hg₁ne : ∀ z ∈ sphere c R, g₁ z ≠ 0 := by
      intro z hz
      have hza : z ≠ a := by
        rintro rfl
        exact (mem_ball.mp hab).ne (mem_sphere.mp hz)
      simp only [hg₁, hza, if_false]
      exact div_ne_zero (hne z hz) (pow_ne_zero _ (sub_ne_zero.mpr hza))
    have hg₁S : ∀ z ∈ closedBall c R, g₁ z = 0 → z ∈ S := by
      intro z hz hgz
      by_cases hza : z = a
      · subst hza; simp [hg₁, hha] at hgz
      · have : g z = 0 := by rw [hgeq z (hcb hz), hgz, mul_zero]
        rcases Finset.mem_insert.mp (hS z hz this) with h' | h'
        · exact absurd h' hza
        · exact h'
    obtain ⟨Z₁, u, hZ₁, hud, hune, hfac⟩ := ih g₁ hg₁d hg₁ne hg₁S
    refine ⟨Multiset.replicate k a + Z₁, u, ?_, hud, hune, ?_⟩
    · intro b hb
      rcases Multiset.mem_add.mp hb with hb | hb
      · rw [Multiset.eq_of_mem_replicate hb]; exact hab
      · exact hZ₁ b hb
    · intro z hz
      rw [hgeq z hz, hfac z hz, zprod_add, zprod_replicate]
      ring

/-- **Argument principle** (with a holomorphic weight): for `G = ∏_{a ∈ Z} (t - a) · u` on `V`
with `u` zero-free on the closed disc, `∮ φ G'/G = 2πi ∑_{a ∈ Z} φ(a)`. -/
lemma circleIntegral_mul_logDeriv_zprod {Z : Multiset ℂ} {u φ : ℂ → ℂ} {c : ℂ} {R : ℝ}
    {V : Set ℂ} (hV : IsOpen V) (hcb : closedBall c R ⊆ V) (hR : 0 < R)
    (hZ : ∀ a ∈ Z, a ∈ ball c R) (hu : DifferentiableOn ℂ u V)
    (hune : ∀ z ∈ closedBall c R, u z ≠ 0) (hφ : DifferentiableOn ℂ φ V) :
    ∀ G : ℂ → ℂ, (∀ t ∈ V, G t = zprod Z t * u t) →
    (∮ t in C(c, R), φ t * (deriv G t / G t)) = (2 * π * I) * (Z.map φ).sum := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro G hGV
    simp only [Multiset.map_zero, Multiset.sum_zero, mul_zero]
    have hGu : ∀ t ∈ V, G t = u t := fun t ht => by simpa using hGV t ht
    have hGd : DifferentiableOn ℂ G V := hu.congr hGu
    have hdu : DifferentiableOn ℂ (deriv G) V := (hGd.analyticOnNhd hV).deriv.differentiableOn
    have hGne : ∀ z ∈ closedBall c R, G z ≠ 0 := fun z hz => by rw [hGu z (hcb hz)]; exact hune z hz
    apply circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
    · refine ContinuousOn.mul (hφ.continuousOn.mono hcb) ?_
      exact ContinuousOn.div (hdu.continuousOn.mono hcb) (hGd.continuousOn.mono hcb) hGne
    · intro z hz
      have hzV : z ∈ V := hcb (ball_subset_closedBall hz.1)
      have hzc : z ∈ closedBall c R := ball_subset_closedBall hz.1
      exact ((hφ z hzV).differentiableAt (hV.mem_nhds hzV)).mul
        (((hdu z hzV).differentiableAt (hV.mem_nhds hzV)).div
          ((hGd z hzV).differentiableAt (hV.mem_nhds hzV)) (hGne z hzc))
  | cons a Z ih =>
    intro G₀ hG₀
    have haB : a ∈ ball c R := hZ a (Multiset.mem_cons_self a Z)
    have hZ' : ∀ b ∈ Z, b ∈ ball c R := fun b hb => hZ b (Multiset.mem_cons_of_mem hb)
    set G : ℂ → ℂ := fun t => zprod Z t * u t with hG
    have hGd : ∀ t ∈ V, DifferentiableAt ℂ G t := fun t ht =>
      ((differentiable_zprod Z) t).mul ((hu t ht).differentiableAt (hV.mem_nhds ht))
    have hGne : ∀ t ∈ sphere c R, G t ≠ 0 := by
      intro t ht
      refine mul_ne_zero ?_ (hune t (sphere_subset_closedBall ht))
      rw [Ne, zprod_eq_zero_iff]
      intro htZ
      exact (mem_ball.mp (hZ' t htZ)).ne (mem_sphere.mp ht)
    have hG₀V : ∀ t ∈ V, G₀ t = (t - a) * G t := fun t ht => by
      rw [hG₀ t ht]; simp [hG, mul_assoc]
    have heq : EqOn (fun t => φ t * (deriv G₀ t / G₀ t))
        (fun t => (t - a)⁻¹ • φ t + φ t * (deriv G t / G t)) (sphere c R) := by
      intro t ht
      have hta : t - a ≠ 0 := by
        intro h0; rw [sub_eq_zero] at h0; subst h0
        exact (mem_ball.mp haB).ne (mem_sphere.mp ht)
      have htV : t ∈ V := hcb (sphere_subset_closedBall ht)
      have hloc : G₀ =ᶠ[𝓝 t] fun t => (t - a) * G t := by
        filter_upwards [hV.mem_nhds htV] with z hz using hG₀V z hz
      have hd : deriv G₀ t = G t + (t - a) * deriv G t := by
        rw [hloc.deriv_eq]
        have := ((hasDerivAt_id t).sub_const a).mul (hGd t htV).hasDerivAt
        simp only [id] at this
        rw [show (fun t => (t - a) * G t) = (fun x => x - a) * G from rfl, this.deriv]
        ring
      have hGt := hGne t ht
      simp only [hd, hG₀V t htV, smul_eq_mul]
      field_simp
    rw [circleIntegral.integral_congr hR.le heq]
    have hcontG : ContinuousOn (fun t => φ t * (deriv G t / G t)) (sphere c R) := by
      have hdG : DifferentiableOn ℂ (deriv G) V := by
        have hGV : DifferentiableOn ℂ G V := fun t ht => (hGd t ht).differentiableWithinAt
        exact (hGV.analyticOnNhd hV).deriv.differentiableOn
      refine ContinuousOn.mul (hφ.continuousOn.mono (sphere_subset_closedBall.trans hcb)) ?_
      refine ContinuousOn.div (hdG.continuousOn.mono (sphere_subset_closedBall.trans hcb)) ?_ hGne
      exact fun t ht => (hGd t (hcb (sphere_subset_closedBall ht))).continuousAt.continuousWithinAt
    have hint1 : CircleIntegrable (fun t => (t - a)⁻¹ • φ t) c R := by
      refine ContinuousOn.circleIntegrable hR.le ?_
      show ContinuousOn (fun t => (t - a)⁻¹ * φ t) _
      refine ContinuousOn.mul ?_ (hφ.continuousOn.mono (sphere_subset_closedBall.trans hcb))
      refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
      intro t ht h0; simp only [Pi.sub_apply, id, sub_eq_zero] at h0; subst h0
      exact (mem_ball.mp haB).ne (mem_sphere.mp ht)
    rw [circleIntegral.integral_add hint1 (hcontG.circleIntegrable hR.le), ih hZ' G (fun _ _ => rfl),
      (hφ.mono hcb).circleIntegral_sub_inv_smul haB]
    simp only [Multiset.map_cons, Multiset.sum_cons, smul_eq_mul]
    ring

end LeblSCV.Dev

-- ===== Param =====

/-! Parametric circle integrals and the parametric argument principle. -/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace LeblSCV.Dev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A circle integral of a jointly holomorphic integrand depends holomorphically on the
parameter. -/
lemma differentiableAt_circleIntegral_param {Φ : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hΦ : DifferentiableOn ℂ Φ O) {z₀ : E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hsub : ∀ t ∈ sphere c R, (z₀, t) ∈ O) :
    DifferentiableAt ℂ (fun z => ∮ t in C(c, R), Φ (z, t)) z₀ := by
  set K : Set (E × ℂ) := (fun t => (z₀, t)) '' sphere c R with hK
  have hKc : IsCompact K := (isCompact_sphere c R).image (by fun_prop)
  have hKO : K ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hO hKO
  have hK2 : IsCompact (cthickening (δ / 2) K) := hKc.cthickening
  have hK2O : cthickening (δ / 2) K ⊆ O :=
    (cthickening_mono (by linarith) K).trans hδO
  have hdΦ : DifferentiableOn ℂ (fderiv ℂ Φ) O := differentiableOn_fderiv hO hΦ
  obtain ⟨C, hC⟩ := hK2.exists_bound_of_continuousOn (hdΦ.continuousOn.mono hK2O)
  have hmem : ∀ z ∈ ball z₀ (δ / 2), ∀ t ∈ sphere c R, (z, t) ∈ cthickening (δ / 2) K := by
    intro z hz t ht
    refine Metric.mem_cthickening_of_dist_le _ (z₀, t) _ _ ⟨t, ht, rfl⟩ ?_
    rw [Prod.dist_eq]
    simp only [dist_self]
    exact max_le (mem_ball.mp hz).le (by linarith)
  set L : E →L[ℂ] E × ℂ := ContinuousLinearMap.inl ℂ E ℂ with hL
  refine (hasFDerivAt_circleIntegral_param (Φ := fun z t => Φ (z, t))
    (Φ' := fun z t => (fderiv ℂ Φ (z, t)).comp L) (C := C * ‖L‖) hR
    (ball_mem_nhds z₀ (half_pos hδ)) ?_ ?_ ?_ ?_).differentiableAt
  · intro z hz
    refine (hΦ.continuousOn.mono ?_).comp (by fun_prop) (mapsTo_image _ _)
    rintro _ ⟨t, ht, rfl⟩; exact hK2O (hmem z hz t ht)
  · refine Continuous.aestronglyMeasurable ?_
    have hcm : Continuous (fun θ : ℝ => (z₀, circleMap c R θ)) := by fun_prop
    exact ((ContinuousLinearMap.compL ℂ E (E × ℂ) ℂ).flip L).continuous.comp
      (hdΦ.continuousOn.comp_continuous hcm
        (fun θ => hsub _ (circleMap_mem_sphere c hR θ)))
  · intro z hz t ht
    have hzt : (z, t) ∈ O := hK2O (hmem z hz t ht)
    have hd := ((hΦ _ hzt).differentiableAt (hO.mem_nhds hzt)).hasFDerivAt
    have hi : HasFDerivAt (fun z : E => (z, t)) L z := by
      exact hasFDerivAt_prodMk_left z t
    exact hd.comp z hi
  · intro z hz t ht
    calc ‖(fderiv ℂ Φ (z, t)).comp L‖ ≤ ‖fderiv ℂ Φ (z, t)‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ‖L‖ := by gcongr; exact hC _ (hmem z hz t ht)

/-- Weighted zero sum of `t ↦ G (z, t)` on the disc `ball c R`, written as a contour integral. -/
noncomputable def rootSum (G : E × ℂ → ℂ) (c : ℂ) (R : ℝ) (φ : ℂ → ℂ) (z : E) : ℂ :=
  (2 * π * I)⁻¹ * ∮ t in C(c, R), φ t * (deriv (fun t => G (z, t)) t / G (z, t))

lemma deriv_slice_eq {G : E × ℂ → ℂ} {z : E} {t : ℂ} (hG : DifferentiableAt ℂ G (z, t)) :
    deriv (fun t => G (z, t)) t = fderiv ℂ G (z, t) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℂ => (z, s)) ((0 : E), (1 : ℂ)) t :=
    (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
  exact (hG.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- If `{z} × closedBall c R ⊆ O` with `O` open, there is a slightly larger open disc. -/
lemma exists_ball_slice_subset {O : Set (E × ℂ)} (hO : IsOpen O) {z : E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ t ∈ closedBall c R, (z, t) ∈ O) :
    ∃ R' > R, ∀ t ∈ ball c R', (z, t) ∈ O := by
  have hO' : IsOpen ((fun t : ℂ => (z, t)) ⁻¹' O) := hO.preimage (by fun_prop)
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall c R).exists_thickening_subset_open hO' h
  refine ⟨δ + R, by linarith, fun t ht => ?_⟩
  rw [← thickening_closedBall hδ hR] at ht
  exact hδs ht

lemma deriv_zprod_of_mem {Z : Multiset ℂ} {a : ℂ} (ha : a ∈ Z) :
    deriv (zprod Z) a = zprod (Z.erase a) a := by
  have hZ : zprod Z = fun t => (t - a) * zprod (Z.erase a) t := by
    funext t; conv_lhs => rw [← Multiset.cons_erase ha]
    rw [zprod_cons]
  rw [hZ]
  have := ((hasDerivAt_id a).sub_const a).mul ((differentiable_zprod (Z.erase a)) a).hasDerivAt
  simp only [id, sub_self, zero_mul, one_mul, add_zero] at this
  exact this.deriv

lemma deriv_zprod_ne_zero_iff {Z : Multiset ℂ} {a : ℂ} (ha : a ∈ Z) :
    deriv (zprod Z) a ≠ 0 ↔ Z.count a = 1 := by
  rw [deriv_zprod_of_mem ha, Ne, zprod_eq_zero_iff, ← Multiset.count_eq_zero,
    Multiset.count_erase_self]
  have := Multiset.count_pos.mpr ha
  omega

/-- **Parametric argument principle, pointwise part.** -/
lemma rootSum_spec {G : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {z : E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ∀ t ∈ closedBall c R, (z, t) ∈ O) (hne : ∀ t ∈ sphere c R, G (z, t) ≠ 0) :
    ∃ Z : Multiset ℂ, (∀ a, a ∈ Z ↔ a ∈ ball c R ∧ G (z, a) = 0) ∧
      (∀ (φ : ℂ → ℂ) (W : Set ℂ), IsOpen W → closedBall c R ⊆ W → DifferentiableOn ℂ φ W →
        rootSum G c R φ z = (Z.map φ).sum) ∧
      (∀ a ∈ Z, (fderiv ℂ G (z, a) (0, 1) ≠ 0 ↔ Z.count a = 1)) := by
  obtain ⟨R', hR', hR'O⟩ := exists_ball_slice_subset hO hR.le hz
  set g : ℂ → ℂ := fun t => G (z, t) with hg
  have hgd : DifferentiableOn ℂ g (ball c R') := by
    intro t ht
    have := hR'O t ht
    exact ((hG _ this).differentiableAt (hO.mem_nhds this)).comp t
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (z, s)) t) |>.differentiableWithinAt
  have hcb : closedBall c R ⊆ ball c R' := closedBall_subset_ball hR'
  obtain ⟨Z, u, hZ, hud, hune, hfac⟩ := exists_zprod_factor isOpen_ball
    (convex_ball c R').isPreconnected hcb hgd hne hR
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro haZ
      refine ⟨hZ a haZ, ?_⟩
      rw [show G (z, a) = g a from rfl, hfac a (hcb (ball_subset_closedBall (hZ a haZ))),
        zprod_eq_zero_iff.mpr haZ, zero_mul]
    · rintro ⟨hab, hga⟩
      have h0 : zprod Z a * u a = 0 := by
        rw [← hfac a (hcb (ball_subset_closedBall hab))]; exact hga
      rcases mul_eq_zero.mp h0 with h | h
      · exact zprod_eq_zero_iff.mp h
      · exact absurd h (hune a (ball_subset_closedBall hab))
  · intro φ W hW hcbW hφ
    have hV : IsOpen (ball c R' ∩ W) := isOpen_ball.inter hW
    have hint := circleIntegral_mul_logDeriv_zprod hV (subset_inter hcb hcbW) hR
      hZ (hud.mono inter_subset_left) hune (hφ.mono inter_subset_right) g
      (fun t ht => hfac t ht.1)
    simp only [rootSum]
    rw [show (fun t => G (z, t)) = g from rfl, hint]
    field_simp
  · intro a haZ
    have haB : a ∈ ball c R' := hcb (ball_subset_closedBall (hZ a haZ))
    have hO' : (z, a) ∈ O := hR'O a haB
    rw [← deriv_slice_eq ((hG _ hO').differentiableAt (hO.mem_nhds hO'))]
    have hloc : (fun t => G (z, t)) =ᶠ[𝓝 a] fun t => zprod Z t * u t := by
      filter_upwards [isOpen_ball.mem_nhds haB] with t ht using hfac t ht
    rw [hloc.deriv_eq]
    have hua := (hud a haB).differentiableAt (isOpen_ball.mem_nhds haB)
    have hd := ((differentiable_zprod Z) a).hasDerivAt.mul hua.hasDerivAt
    rw [show (fun t => zprod Z t * u t) = zprod Z * u from rfl, hd.deriv,
      zprod_eq_zero_iff.mpr haZ, zero_mul, add_zero, ← deriv_zprod_ne_zero_iff haZ]
    exact ⟨fun h h' => h (by rw [h', zero_mul]),
      fun h h' => h ((mul_eq_zero.mp h').resolve_right
        (hune a (ball_subset_closedBall (hZ a haZ))))⟩

/-- **Parametric argument principle, holomorphy part.** The weighted zero sums depend
holomorphically on the parameter. -/
lemma rootSum_differentiableOn {G : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {φ : ℂ → ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hsW : sphere c R ⊆ W) (hφ : DifferentiableOn ℂ φ W) {V : Set E}
    (hV : ∀ z ∈ V, ∀ t ∈ sphere c R, (z, t) ∈ O ∧ G (z, t) ≠ 0) :
    DifferentiableOn ℂ (rootSum G c R φ) V := by
  set O' : Set (E × ℂ) := {w | w ∈ O ∧ G w ≠ 0} ∩ (Prod.snd ⁻¹' W) with hO'
  have hO'o : IsOpen O' := by
    refine IsOpen.inter ?_ (hW.preimage continuous_snd)
    exact hG.continuousOn.isOpen_inter_preimage hO isOpen_ne
  set Φ : E × ℂ → ℂ := fun w => φ w.2 * (fderiv ℂ G w (0, 1) / G w) with hΦ
  have hD : DifferentiableOn ℂ (fun w => fderiv ℂ G w (0, 1)) O :=
    differentiableOn_fderiv_apply hO hG _
  have hΦd : DifferentiableOn ℂ Φ O' := by
    intro w hw
    refine DifferentiableWithinAt.mul ?_ ?_
    · exact ((hφ _ hw.2).differentiableAt (hW.mem_nhds hw.2)).comp w
        differentiableAt_snd |>.differentiableWithinAt
    · have hO'O : O' ⊆ O := fun x hx => hx.1.1
      have h1 := (hD w hw.1.1).mono hO'O
      have h2 := ((hG w hw.1.1).mono hO'O).inv hw.1.2
      have h3 := h1.fun_mul h2
      refine h3.congr (fun x _ => ?_) ?_ <;> simp [div_eq_mul_inv]
  intro z hz
  have hsub : ∀ t ∈ sphere c R, (z, t) ∈ O' := fun t ht =>
    ⟨⟨(hV z hz t ht).1, (hV z hz t ht).2⟩, hsW ht⟩
  have hdiff := (differentiableAt_circleIntegral_param hO'o hΦd hR hsub).const_mul
    ((2 * π * I : ℂ)⁻¹)
  refine DifferentiableWithinAt.congr hdiff.differentiableWithinAt (fun y hy => ?_) ?_
  · simp only [rootSum]
    congr 1
    refine circleIntegral.integral_congr hR (fun t ht => ?_)
    have hyO := (hV y hy t ht).1
    simp only [hΦ, deriv_slice_eq ((hG _ hyO).differentiableAt (hO.mem_nhds hyO))]
  · simp only [rootSum]
    congr 1
    refine circleIntegral.integral_congr hR (fun t ht => ?_)
    have hyO := (hV z hz t ht).1
    simp only [hΦ, deriv_slice_eq ((hG _ hyO).differentiableAt (hO.mem_nhds hyO))]

end LeblSCV.Dev

-- ===== Implicit =====

/-! Holomorphic implicit function theorem (one equation), via root counting. -/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace LeblSCV.Dev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
lemma eventually_slice_mem {P : Set (E × ℂ)} (hP : IsOpen P) {K : Set ℂ} (hK : IsCompact K)
    {z₀ : E} (h : ∀ t ∈ K, (z₀, t) ∈ P) : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ K, (z, t) ∈ P :=
  hK.eventually_forall_of_forall_eventually (P := fun z t => (z, t) ∈ P)
    (fun t ht => hP.mem_nhds (h t ht))

omit [FiniteDimensional ℂ E] in
lemma eventually_eq_of_nat_valued {f : E → ℂ} {z₀ : E} (hf : ContinuousAt f z₀)
    (hn : ∀ᶠ z in 𝓝 z₀, ∃ n : ℕ, f z = n) : ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
  obtain ⟨n₀, hn₀⟩ := hn.self_of_nhds
  have hball : ∀ᶠ z in 𝓝 z₀, dist (f z) (f z₀) < 1 / 2 :=
    (Metric.tendsto_nhds.mp hf) _ (by norm_num)
  filter_upwards [hn, hball] with z ⟨n, hz⟩ hd
  rw [hz, hn₀] at hd ⊢
  have hd' : |(n : ℝ) - n₀| < 1 / 2 := by
    rw [Complex.dist_eq] at hd
    have : ((n : ℂ) - n₀) = (((n : ℝ) - n₀ : ℝ) : ℂ) := by push_cast; ring
    rwa [this, Complex.norm_real, Real.norm_eq_abs] at hd
  rcases lt_trichotomy n n₀ with h | h | h
  · have : (n : ℝ) + 1 ≤ n₀ := by exact_mod_cast h
    rw [abs_lt] at hd'; linarith
  · rw [h]
  · have : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [abs_lt] at hd'; linarith

lemma rootSum_one_eq_card {G : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {z : E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ∀ t ∈ closedBall c R, (z, t) ∈ O) (hne : ∀ t ∈ sphere c R, G (z, t) ≠ 0) :
    ∃ Z : Multiset ℂ, (∀ a, a ∈ Z ↔ a ∈ ball c R ∧ G (z, a) = 0) ∧
      (∀ a ∈ Z, (fderiv ℂ G (z, a) (0, 1) ≠ 0 ↔ Z.count a = 1)) ∧
      rootSum G c R (fun _ => 1) z = Multiset.card Z ∧
      rootSum G c R id z = Z.sum := by
  obtain ⟨Z, hmem, hsum, hder⟩ := rootSum_spec hO hG hR hz hne
  refine ⟨Z, hmem, hder, ?_, ?_⟩
  · rw [hsum (fun _ => 1) univ isOpen_univ (subset_univ _) (differentiableOn_const 1)]
    simp
  · rw [hsum id univ isOpen_univ (subset_univ _) differentiableOn_id]
    simp

/-- The number of zeros (with multiplicity) in a disc is locally constant in the parameter. -/
lemma rootCount_eventually {G : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {z₀ : E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hz₀ : ∀ t ∈ closedBall c R, (z₀, t) ∈ O) (hne₀ : ∀ t ∈ sphere c R, G (z₀, t) ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, (∀ t ∈ closedBall c R, (z, t) ∈ O) ∧ (∀ t ∈ sphere c R, G (z, t) ≠ 0) ∧
      rootSum G c R (fun _ => 1) z = rootSum G c R (fun _ => 1) z₀ := by
  set P : Set (E × ℂ) := {w | w ∈ O ∧ G w ≠ 0} with hP
  have hPo : IsOpen P := hG.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have h1 := eventually_slice_mem hO (isCompact_closedBall c R) hz₀
  have h2 := eventually_slice_mem hPo (isCompact_sphere c R)
    (fun t ht => ⟨hz₀ t (sphere_subset_closedBall ht), hne₀ t ht⟩)
  set V : Set E := {z | ∀ t ∈ sphere c R, (z, t) ∈ P} with hV
  have hVn : V ∈ 𝓝 z₀ := h2
  have hdiff := rootSum_differentiableOn (φ := fun _ => 1) hO hG hR.le isOpen_univ
    (subset_univ _) (differentiableOn_const 1) (V := V) (fun z hz t ht => hz t ht)
  have hcont : ContinuousAt (rootSum G c R (fun _ => 1)) z₀ :=
    ((hdiff z₀ (mem_of_mem_nhds hVn)).differentiableAt hVn).continuousAt
  have hnat : ∀ᶠ z in 𝓝 z₀, ∃ n : ℕ, rootSum G c R (fun _ => 1) z = n := by
    filter_upwards [h1, h2] with z hz1 hz2
    obtain ⟨Z, -, -, hc, -⟩ := rootSum_one_eq_card hO hG hR hz1 (fun t ht => (hz2 t ht).2)
    exact ⟨_, hc⟩
  filter_upwards [h1, h2, eventually_eq_of_nat_valued hcont hnat] with z hz1 hz2 hz3
  exact ⟨hz1, fun t ht => (hz2 t ht).2, hz3⟩

/-- **Holomorphic implicit function theorem** (one equation, graph form). -/
lemma implicit_graph {G : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {x : E × ℂ} (hx : x ∈ O) (hGx : G x = 0)
    (hd : fderiv ℂ G x (0, 1) ≠ 0) :
    ∃ (δ ε : ℝ) (φ : E → ℂ), 0 < δ ∧ 0 < ε ∧ DifferentiableOn ℂ φ (ball x.1 δ) ∧
      (∀ w ∈ ball x.1 δ, φ w ∈ ball x.2 ε) ∧ ball x.1 δ ×ˢ closedBall x.2 ε ⊆ O ∧
      ∀ w ∈ ball x.1 δ, ∀ s ∈ ball x.2 ε, G (w, s) = 0 ↔ s = φ w := by
  obtain ⟨x1, x2⟩ := x
  simp only at hx hGx hd ⊢
  have hGd : DifferentiableAt ℂ G (x1, x2) := (hG _ hx).differentiableAt (hO.mem_nhds hx)
  have hder : HasDerivAt (fun s => G (x1, s)) (fderiv ℂ G (x1, x2) (0, 1)) x2 := by
    have h1 : HasDerivAt (fun s : ℂ => (x1, s)) ((0 : E), (1 : ℂ)) x2 :=
      (hasDerivAt_const x2 x1).prodMk (hasDerivAt_id x2)
    exact hGd.hasFDerivAt.comp_hasDerivAt x2 h1
  have hne_ev : ∀ᶠ s in 𝓝[≠] x2, G (x1, s) ≠ 0 := by
    have := hder.eventually_ne hd (c := 0)
    exact this
  have hO_ev : ∀ᶠ s in 𝓝 x2, (x1, s) ∈ O :=
    (hO.preimage (by fun_prop : Continuous fun s : ℂ => (x1, s))).mem_nhds hx
  obtain ⟨ε₀, hε₀, hε₀s⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp hne_ev).and hO_ev)
  set ε : ℝ := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεball : ∀ s ∈ closedBall x2 ε, s ∈ ball x2 ε₀ := fun s hs =>
    closedBall_subset_ball (by linarith) hs
  have hz₀ : ∀ t ∈ closedBall x2 ε, (x1, t) ∈ O := fun t ht => (hε₀s t (hεball t ht)).2
  have hne₀ : ∀ t ∈ sphere x2 ε, G (x1, t) ≠ 0 := by
    intro t ht
    refine (hε₀s t (hεball t (sphere_subset_closedBall ht))).1 ?_
    rintro rfl; simp at ht; linarith
  -- at the base point the zero multiset is `{x2}`
  obtain ⟨Z₀, hZ₀m, hZ₀d, hZ₀c, -⟩ := rootSum_one_eq_card hO hG hε hz₀ hne₀
  have hZ₀ : Z₀ = {x2} := by
    have hx2 : x2 ∈ Z₀ := (hZ₀m x2).mpr ⟨mem_ball_self hε, hGx⟩
    have hall : ∀ b ∈ Z₀, b = x2 := by
      intro b hb
      obtain ⟨hb1, hb2⟩ := (hZ₀m b).mp hb
      by_contra hbx
      exact (hε₀s b (hεball b (ball_subset_closedBall hb1))).1 hbx hb2
    have hcount : Z₀.count x2 = 1 := (hZ₀d x2 hx2).mp hd
    have hcard : Z₀.count x2 = Multiset.card Z₀ :=
      Multiset.count_eq_card.mpr (fun b hb => (hall b hb).symm)
    rw [Multiset.eq_replicate_card.mpr hall, ← hcard, hcount]
    rfl
  -- nearby, there is exactly one zero
  have hev := rootCount_eventually hO hG hε hz₀ hne₀
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set φ : E → ℂ := rootSum G x2 ε id with hφdef
  have hone : ∀ w ∈ ball x1 δ, ∃ a, (∀ s, s ∈ ball x2 ε ∧ G (w, s) = 0 ↔ s = a) ∧ φ w = a := by
    intro w hw
    obtain ⟨hw1, hw2, hw3⟩ := hδs w hw
    obtain ⟨Z, hZm, -, hZc, hZs⟩ := rootSum_one_eq_card hO hG hε hw1 hw2
    rw [hw3, hZ₀c, hZ₀] at hZc
    have hcard : Multiset.card Z = 1 := by exact_mod_cast hZc.symm
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    refine ⟨a, fun s => ?_, by rw [hφdef, hZs]; simp⟩
    rw [← hZm s]; simp
  refine ⟨δ, ε, φ, hδ, hε, ?_, ?_, ?_, ?_⟩
  · have := rootSum_differentiableOn (φ := id) hO hG hε.le isOpen_univ (subset_univ _)
      differentiableOn_id (V := ball x1 δ) (fun z hz t ht =>
        ⟨(hδs z hz).1 t (sphere_subset_closedBall ht), (hδs z hz).2.1 t ht⟩)
    exact this
  · intro w hw
    obtain ⟨a, ha, hφa⟩ := hone w hw
    rw [hφa]; exact ((ha a).mpr rfl).1
  · rintro ⟨w, s⟩ ⟨hw, hs⟩
    exact (hδs w hw).1 s hs
  · intro w hw s hs
    obtain ⟨a, ha, hφa⟩ := hone w hw
    rw [hφa, ← ha s]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩

end LeblSCV.Dev

-- ===== Coord =====

/-! Coordinates: splitting off one coordinate of `ℂ^{d+1}`, and regular points from graphs. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

/-- `z ↦ (z ∘ j.succAbove, z j)`. -/
noncomputable def splitL {d : ℕ} (j : Fin (d + 1)) :
    (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) × ℂ where
  toFun z := (Fin.removeNth j z, z j)
  invFun p := Fin.insertNth j p.2 p.1
  map_add' x y := by ext <;> simp [Fin.removeNth]
  map_smul' c x := by ext <;> simp [Fin.removeNth]
  left_inv z := by simp [Fin.insertNth_eq_iff]
  right_inv p := by
    obtain ⟨w, s⟩ := p
    ext i
    · simp [Fin.removeNth]
    · simp

/-- Continuous version of `splitL`. -/
noncomputable def split {d : ℕ} (j : Fin (d + 1)) :
    (Fin (d + 1) → ℂ) ≃L[ℂ] (Fin d → ℂ) × ℂ :=
  (splitL j).toContinuousLinearEquiv

@[simp] lemma split_apply {d : ℕ} (j : Fin (d + 1)) (z : Fin (d + 1) → ℂ) :
    split j z = (Fin.removeNth j z, z j) := rfl

@[simp] lemma split_symm_apply {d : ℕ} (j : Fin (d + 1)) (p : (Fin d → ℂ) × ℂ) :
    (split j).symm p = Fin.insertNth j p.2 p.1 := rfl

lemma split_symm_zero_one {d : ℕ} (j : Fin (d + 1)) :
    (split j).symm ((0 : Fin d → ℂ), (1 : ℂ)) = Pi.single j 1 := by
  rw [split_symm_apply]
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp
  · simp [Pi.single_apply, Fin.succAbove_ne]

/-- The equivalence `Fin (d+1) ≃ Fin d ⊕ Fin 1` sending `j` to `inr 0`. -/
def eqvAt {d : ℕ} (j : Fin (d + 1)) : Fin (d + 1) ≃ Fin d ⊕ Fin 1 :=
  (finSuccEquiv' j).trans ((Equiv.optionEquivSumPUnit.{0, 0} (Fin d)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{1} (Fin 1))))

@[simp] lemma eqvAt_symm_inl {d : ℕ} (j : Fin (d + 1)) (i : Fin d) :
    (eqvAt j).symm (Sum.inl i) = j.succAbove i := by
  simp [eqvAt]

@[simp] lemma eqvAt_symm_inr {d : ℕ} (j : Fin (d + 1)) (i : Fin 1) :
    (eqvAt j).symm (Sum.inr i) = j := by
  simp [eqvAt]

/-- A graph over the coordinate hyperplane `z_j = 0` is a regular point of dimension `d`. -/
lemma isRegularPointOfDim_of_graph {d : ℕ} {X : Set (Fin (d + 1) → ℂ)} {x : Fin (d + 1) → ℂ}
    (hx : x ∈ X) (j : Fin (d + 1)) {δ ε : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (Fin.removeNth j x) δ))
    (hφb : ∀ w ∈ ball (Fin.removeNth j x) δ, φ w ∈ ball (x j) ε)
    (hX : ∀ w ∈ ball (Fin.removeNth j x) δ, ∀ s ∈ ball (x j) ε,
      Fin.insertNth j s w ∈ X ↔ s = φ w)
    (hδ : 0 < δ) (hε : 0 < ε) :
    IsRegularPointOfDim X x d := by
  refine ⟨hx, 1, eqvAt j, ball (Fin.removeNth j x) δ, {v : Fin 1 → ℂ | v 0 ∈ ball (x j) ε},
    fun w _ => φ w, isOpen_ball, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_apply 0).isOpen_preimage _ isOpen_ball
  · show (fun i => x ((eqvAt j).symm (Sum.inl i))) ∈ ball (Fin.removeNth j x) δ
    simp only [eqvAt_symm_inl]
    exact mem_ball_self hδ
  · show (fun i => x ((eqvAt j).symm (Sum.inr i))) 0 ∈ ball (x j) ε
    simp only [eqvAt_symm_inr]
    exact mem_ball_self hε
  · rw [differentiableOn_pi]; intro _; exact hφ
  · ext z
    simp only [eqvAt_symm_inl, eqvAt_symm_inr, mem_inter_iff, mem_setOf_eq]
    have hz : z = Fin.insertNth j (z j) (Fin.removeNth j z) := by
      simp [Fin.insertNth_eq_iff]
    change (z ∈ X ∧ Fin.removeNth j z ∈ ball (Fin.removeNth j x) δ ∧ z j ∈ ball (x j) ε) ↔
      (Fin.removeNth j z ∈ ball (Fin.removeNth j x) δ ∧ (fun _ => z j) = fun _ => φ (Fin.removeNth j z))
    constructor
    · rintro ⟨hzX, hw, hs⟩
      refine ⟨hw, ?_⟩
      have := (hX _ hw _ hs).mp (by rw [← hz]; exact hzX)
      funext _; exact this
    · rintro ⟨hw, hs⟩
      have hs' : z j = φ (Fin.removeNth j z) := congrFun hs 0
      have hsb : z j ∈ ball (x j) ε := by rw [hs']; exact hφb _ hw
      refine ⟨?_, hw, hsb⟩
      rw [hz]; exact (hX _ hw _ hsb).mpr hs'

lemma exists_coord_fderiv_ne {d : ℕ} {L : (Fin d → ℂ) →L[ℂ] ℂ} (hL : L ≠ 0) :
    ∃ j : Fin d, L (Pi.single j 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hL
  ext v
  simp only [ContinuousLinearMap.zero_apply]
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [h]

/-- A point where `X` is locally the zero set of a holomorphic function with nonzero
differential is a regular point of dimension `d` (in `ℂ^{d+1}`). -/
lemma isRegularPointOfDim_of_fderiv_ne {d : ℕ} {X N : Set (Fin (d + 1) → ℂ)}
    {x : Fin (d + 1) → ℂ} {h : (Fin (d + 1) → ℂ) → ℂ} (hN : IsOpen N) (hxN : x ∈ N)
    (hh : DifferentiableOn ℂ h N) (hXN : ∀ z ∈ N, z ∈ X ↔ h z = 0) (hx : x ∈ X)
    (hd : fderiv ℂ h x ≠ 0) : IsRegularPointOfDim X x d := by
  obtain ⟨j, hj⟩ := exists_coord_fderiv_ne hd
  set O : Set ((Fin d → ℂ) × ℂ) := (split j).symm ⁻¹' N with hO
  have hOo : IsOpen O := hN.preimage (split j).symm.continuous
  set G : (Fin d → ℂ) × ℂ → ℂ := h ∘ (split j).symm with hG
  have hGd : DifferentiableOn ℂ G O := by
    intro w hw
    exact ((hh _ hw).differentiableAt (hN.mem_nhds hw)).comp w
      (split j).symm.differentiableAt |>.differentiableWithinAt
  have hx' : (split j) x ∈ O := by simp [hO, hxN]
  have hGx : G ((split j) x) = 0 := by simp [hG, (hXN x hxN).mp hx]
  have hdG : fderiv ℂ G ((split j) x) (0, 1) ≠ 0 := by
    have hxN' : (split j).symm ((split j) x) ∈ N := by simpa using hxN
    have hc := ((hh _ hxN').differentiableAt (hN.mem_nhds hxN')).hasFDerivAt.comp ((split j) x)
      (split j).symm.hasFDerivAt
    rw [hG, hc.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [show (split (d := d) j).symm ((0 : Fin d → ℂ), (1 : ℂ)) = Pi.single j 1 from split_symm_zero_one j]
    simpa using hj
  obtain ⟨δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ := implicit_graph hOo hGd hx' hGx hdG
  refine isRegularPointOfDim_of_graph hx j (δ := δ) (ε := ε) (φ := φ) ?_ ?_ ?_ hδ hε
  · simpa using hφd
  · simpa using hφb
  · intro w hw s hs
    have hw' : w ∈ ball ((split j) x).1 δ := by simpa using hw
    have hs' : s ∈ ball ((split j) x).2 ε := by simpa using hs
    have hmem : (w, s) ∈ O := hbox ⟨hw', ball_subset_closedBall hs'⟩
    have hN' : Fin.insertNth j s w ∈ N := by simpa [hO] using hmem
    rw [hXN _ hN', ← hiff w hw' s hs']
    simp [hG]

/-- A regular point of dimension `d` of `X ⊆ ℂ^{d+1}`: `X` is near it the zero set of a
holomorphic function with nonzero differential. -/
lemma exists_defining_of_isRegularPointOfDim {d : ℕ} {X : Set (Fin (d + 1) → ℂ)}
    {x : Fin (d + 1) → ℂ} (hreg : IsRegularPointOfDim X x d) :
    ∃ (N : Set (Fin (d + 1) → ℂ)) (h : (Fin (d + 1) → ℂ) → ℂ), IsOpen N ∧ x ∈ N ∧
      DifferentiableOn ℂ h N ∧ (∀ z ∈ N, z ∈ X ↔ h z = 0) ∧ fderiv ℂ h x ≠ 0 := by
  obtain ⟨hx, m, e, U', U'', g, hU', hU'', hx', hx'', hg, hgraph⟩ := hreg
  have hm : m = 1 := by
    have := Fintype.card_congr e
    simp at this; omega
  subst hm
  set j : Fin (d + 1) := e.symm (Sum.inr 0) with hj
  set P : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e.symm (Sum.inl i))) with hP
  set h : (Fin (d + 1) → ℂ) → ℂ := fun z => z j - g (P z) 0 with hh
  set N : Set (Fin (d + 1) → ℂ) :=
    {z | (fun i => z (e.symm (Sum.inl i))) ∈ U' ∧ (fun i => z (e.symm (Sum.inr i))) ∈ U''} with hN
  have hPz : ∀ z, P z = fun i => z (e.symm (Sum.inl i)) := fun z => rfl
  have hNo : IsOpen N := by
    refine (hU'.preimage ?_).inter (hU''.preimage ?_) <;> fun_prop
  have hxN : x ∈ N := ⟨hx', hx''⟩
  have hhd : DifferentiableOn ℂ h N := by
    intro z hz
    refine DifferentiableWithinAt.sub (by fun_prop) ?_
    have h1 : DifferentiableAt ℂ g (P z) := (hg _ (by rw [hPz]; exact hz.1)).differentiableAt
      (hU'.mem_nhds (by rw [hPz]; exact hz.1))
    exact ((differentiableAt_apply (𝕜 := ℂ) 0 _).comp _ h1).comp z P.differentiableAt
      |>.differentiableWithinAt
  refine ⟨N, h, hNo, hxN, hhd, ?_, ?_⟩
  · intro z hz
    have hmem : z ∈ X ↔ z ∈ X ∩ N := ⟨fun h' => ⟨h', hz⟩, fun h' => h'.1⟩
    rw [hmem, show X ∩ N = _ from hgraph]
    simp only [mem_setOf_eq, hh, sub_eq_zero, hPz]
    constructor
    · rintro ⟨-, h2⟩; exact congrFun h2 0
    · intro h2
      refine ⟨hz.1, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]; exact h2
  · intro h0
    have hd := congrArg (fun L => L (Pi.single j (1 : ℂ))) h0
    simp only [ContinuousLinearMap.zero_apply] at hd
    have h1 : DifferentiableAt ℂ g (P x) := (hg _ (by rw [hPz]; exact hx')).differentiableAt
      (hU'.mem_nhds (by rw [hPz]; exact hx'))
    have hcomp : HasFDerivAt h ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (d + 1) => ℂ) j) -
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
          ((fderiv ℂ g (P x)).comp P))) x := by
      refine (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ)
        j).hasFDerivAt.sub ?_
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.comp x
        (h1.hasFDerivAt.comp x P.hasFDerivAt)
    rw [hcomp.fderiv] at hd
    have hP0 : P (Pi.single j 1) = 0 := by
      funext i
      rw [hPz]
      simp only [Pi.zero_apply, hj]
      rw [Pi.single_apply, if_neg]
      intro h'
      exact Sum.inl_ne_inr (e.symm.injective h')
    simp [hP0] at hd

/-- Implicit function theorem in a given coordinate direction `j` (with `∂h/∂z_j ≠ 0`)
is a graph `z_j = φ(z')` over a coordinate hyperplane. -/
lemma exists_graph_of_partial_ne {d : ℕ} {N : Set (Fin (d + 1) → ℂ)}
    {x : Fin (d + 1) → ℂ} {h : (Fin (d + 1) → ℂ) → ℂ} (hN : IsOpen N) (hxN : x ∈ N)
    (hh : DifferentiableOn ℂ h N) (hx : h x = 0) (j : Fin (d + 1))
    (hj : fderiv ℂ h x (Pi.single j 1) ≠ 0) :
    ∃ (δ ε : ℝ) (φ : (Fin d → ℂ) → ℂ), 0 < δ ∧ 0 < ε ∧
      DifferentiableOn ℂ φ (ball (Fin.removeNth j x) δ) ∧
      (∀ w ∈ ball (Fin.removeNth j x) δ, φ w ∈ ball (x j) ε) ∧
      (∀ w ∈ ball (Fin.removeNth j x) δ, ∀ s ∈ closedBall (x j) ε, Fin.insertNth j s w ∈ N) ∧
      ∀ w ∈ ball (Fin.removeNth j x) δ, ∀ s ∈ ball (x j) ε,
        h (Fin.insertNth j s w) = 0 ↔ s = φ w := by
  set O : Set ((Fin d → ℂ) × ℂ) := (split j).symm ⁻¹' N with hO
  have hOo : IsOpen O := hN.preimage (split j).symm.continuous
  set G : (Fin d → ℂ) × ℂ → ℂ := h ∘ (split j).symm with hG
  have hGd : DifferentiableOn ℂ G O := by
    intro w hw
    exact ((hh _ hw).differentiableAt (hN.mem_nhds hw)).comp w
      (split j).symm.differentiableAt |>.differentiableWithinAt
  have hx' : (split j) x ∈ O := by simp [hO, hxN]
  have hGx : G ((split j) x) = 0 := by simp [hG, hx]
  have hdG : fderiv ℂ G ((split j) x) (0, 1) ≠ 0 := by
    have hxN' : (split j).symm ((split j) x) ∈ N := by simpa using hxN
    have hc := ((hh _ hxN').differentiableAt (hN.mem_nhds hxN')).hasFDerivAt.comp ((split j) x)
      (split j).symm.hasFDerivAt
    rw [hG, hc.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [show (split (d := d) j).symm ((0 : Fin d → ℂ), (1 : ℂ)) = Pi.single j 1 from
      split_symm_zero_one j]
    simpa using hj
  obtain ⟨δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ := implicit_graph hOo hGd hx' hGx hdG
  refine ⟨δ, ε, φ, hδ, hε, by simpa using hφd, by simpa using hφb, ?_, ?_⟩
  · intro w hw s hs
    have hmem : (w, s) ∈ O := hbox ⟨by simpa using hw, by simpa using hs⟩
    simpa [hO] using hmem
  · intro w hw s hs
    rw [← hiff w (by simpa using hw) s (by simpa using hs)]
    simp [hG]

/-- Implicit function theorem in coordinates: the zero set of `h` near a point where `dh ≠ 0`
is a graph `z_j = φ(z')` over a coordinate hyperplane. -/
lemma exists_graph_of_fderiv_ne {d : ℕ} {N : Set (Fin (d + 1) → ℂ)}
    {x : Fin (d + 1) → ℂ} {h : (Fin (d + 1) → ℂ) → ℂ} (hN : IsOpen N) (hxN : x ∈ N)
    (hh : DifferentiableOn ℂ h N) (hx : h x = 0) (hd : fderiv ℂ h x ≠ 0) :
    ∃ (j : Fin (d + 1)) (δ ε : ℝ) (φ : (Fin d → ℂ) → ℂ), 0 < δ ∧ 0 < ε ∧
      DifferentiableOn ℂ φ (ball (Fin.removeNth j x) δ) ∧
      (∀ w ∈ ball (Fin.removeNth j x) δ, φ w ∈ ball (x j) ε) ∧
      (∀ w ∈ ball (Fin.removeNth j x) δ, ∀ s ∈ closedBall (x j) ε, Fin.insertNth j s w ∈ N) ∧
      ∀ w ∈ ball (Fin.removeNth j x) δ, ∀ s ∈ ball (x j) ε,
        h (Fin.insertNth j s w) = 0 ↔ s = φ w := by
  obtain ⟨j, hj⟩ := exists_coord_fderiv_ne hd
  exact ⟨j, exists_graph_of_partial_ne hN hxN hh hx j hj⟩

end LeblSCV.Dev

-- ===== Lift =====

/-! Shrinking the chart of a regular point, and lifting regular points through graphs. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

section Chart

variable {d k m : ℕ} (e : Fin d ≃ Fin k ⊕ Fin m)

/-- First block of coordinates. -/
def c1 (z : Fin d → ℂ) : Fin k → ℂ := fun i => z (e.symm (Sum.inl i))
/-- Second block of coordinates. -/
def c2 (z : Fin d → ℂ) : Fin m → ℂ := fun i => z (e.symm (Sum.inr i))
/-- Reassemble. -/
def asm (a : Fin k → ℂ) (b : Fin m → ℂ) : Fin d → ℂ := fun i => Sum.elim a b (e i)

@[simp] lemma c1_asm (a : Fin k → ℂ) (b : Fin m → ℂ) : c1 e (asm e a b) = a := by
  funext i; simp [c1, asm]
@[simp] lemma c2_asm (a : Fin k → ℂ) (b : Fin m → ℂ) : c2 e (asm e a b) = b := by
  funext i; simp [c2, asm]
@[simp] lemma asm_c1_c2 (z : Fin d → ℂ) : asm e (c1 e z) (c2 e z) = z := by
  funext i
  simp only [asm, c1, c2]
  rcases h : e i with a | b
  · simp only [Sum.elim_inl, c1]; rw [← h, Equiv.symm_apply_apply]
  · simp only [Sum.elim_inr, c2]; rw [← h, Equiv.symm_apply_apply]

lemma continuous_c1 : Continuous (c1 e) := by unfold c1; fun_prop
lemma continuous_c2 : Continuous (c2 e) := by unfold c2; fun_prop
lemma continuous_asm : Continuous (fun p : (Fin k → ℂ) × (Fin m → ℂ) => asm e p.1 p.2) := by
  unfold asm
  refine continuous_pi fun i => ?_
  rcases e i with a | b
  · simp only [Sum.elim_inl]; fun_prop
  · simp only [Sum.elim_inr]; fun_prop

lemma differentiable_asm : Differentiable ℂ (fun p : (Fin k → ℂ) × (Fin m → ℂ) => asm e p.1 p.2) := by
  unfold asm
  rw [differentiable_pi]
  intro i
  rcases e i with a | b
  · simp only [Sum.elim_inl]; fun_prop
  · simp only [Sum.elim_inr]; fun_prop

end Chart

/-- Unfolded form of `IsRegularPointOfDim` with named chart maps. -/
lemma isRegularPointOfDim_iff {d k : ℕ} {A : Set (Fin d → ℂ)} {w : Fin d → ℂ} :
    IsRegularPointOfDim A w k ↔ w ∈ A ∧ ∃ (m : ℕ) (e : Fin d ≃ Fin k ⊕ Fin m)
      (U' : Set (Fin k → ℂ)) (U'' : Set (Fin m → ℂ)) (g : (Fin k → ℂ) → (Fin m → ℂ)),
      IsOpen U' ∧ IsOpen U'' ∧ c1 e w ∈ U' ∧ c2 e w ∈ U'' ∧ DifferentiableOn ℂ g U' ∧
      ∀ z, (z ∈ A ∧ c1 e z ∈ U' ∧ c2 e z ∈ U'') ↔ (c1 e z ∈ U' ∧ c2 e z = g (c1 e z)) := by
  constructor
  · rintro ⟨hw, m, e, U', U'', g, h1, h2, h3, h4, h5, h6⟩
    exact ⟨hw, m, e, U', U'', g, h1, h2, h3, h4, h5, fun z => Set.ext_iff.mp h6 z⟩
  · rintro ⟨hw, m, e, U', U'', g, h1, h2, h3, h4, h5, h6⟩
    exact ⟨hw, m, e, U', U'', g, h1, h2, h3, h4, h5, Set.ext fun z => h6 z⟩

/-- The chart of a regular point can be shrunk into any neighbourhood. -/
lemma isRegularPointOfDim_shrink {d k : ℕ} {A : Set (Fin d → ℂ)} {w : Fin d → ℂ}
    (hreg : IsRegularPointOfDim A w k) {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω) (hwΩ : w ∈ Ω) :
    ∃ (m : ℕ) (e : Fin d ≃ Fin k ⊕ Fin m)
      (U' : Set (Fin k → ℂ)) (U'' : Set (Fin m → ℂ)) (g : (Fin k → ℂ) → (Fin m → ℂ)),
      IsOpen U' ∧ IsOpen U'' ∧ c1 e w ∈ U' ∧ c2 e w ∈ U'' ∧ DifferentiableOn ℂ g U' ∧
      (∀ z, (z ∈ A ∧ c1 e z ∈ U' ∧ c2 e z ∈ U'') ↔ (c1 e z ∈ U' ∧ c2 e z = g (c1 e z))) ∧
      (∀ a ∈ U', ∀ b ∈ U'', asm e a b ∈ Ω) ∧ (∀ a ∈ U', g a ∈ U'') := by
  obtain ⟨hw, m, e, U₀', U₀'', g, h1, h2, h3, h4, h5, h6⟩ := isRegularPointOfDim_iff.mp hreg
  -- product neighbourhood inside `Ω`
  have hopen : IsOpen ((fun p : (Fin k → ℂ) × (Fin m → ℂ) => asm e p.1 p.2) ⁻¹' Ω) :=
    hΩ.preimage (continuous_asm e)
  have hmem : (c1 e w, c2 e w) ∈ (fun p : (Fin k → ℂ) × (Fin m → ℂ) => asm e p.1 p.2) ⁻¹' Ω := by
    simpa using hwΩ
  obtain ⟨O', O'', hO', hO'', hwO', hwO'', hprod⟩ := isOpen_prod_iff.mp hopen _ _ hmem
  have hgw : g (c1 e w) = c2 e w := ((h6 w).mp ⟨hw, h3, h4⟩).2.symm
  set U'' := U₀'' ∩ O'' with hU''
  set U' := U₀' ∩ O' ∩ (U₀' ∩ g ⁻¹' U'') with hU'
  have hU'o : IsOpen U' := by
    refine (h1.inter hO').inter ?_
    exact h5.continuousOn.isOpen_inter_preimage h1 (h2.inter hO'')
  refine ⟨m, e, U', U'', g, hU'o, h2.inter hO'', ⟨⟨h3, hwO'⟩, h3, ?_⟩, ⟨h4, hwO''⟩,
    h5.mono (fun a ha => ha.1.1), ?_, ?_, fun a ha => ha.2.2⟩
  · show g (c1 e w) ∈ U''
    rw [hgw]; exact ⟨h4, hwO''⟩
  · intro z
    constructor
    · rintro ⟨hzA, hz1, hz2⟩
      exact ⟨hz1, ((h6 z).mp ⟨hzA, hz1.1.1, hz2.1⟩).2⟩
    · rintro ⟨hz1, hz2⟩
      have hz2' : c2 e z ∈ U'' := by rw [hz2]; exact hz1.2.2
      exact ⟨((h6 z).mpr ⟨hz1.1.1, hz2⟩).1, hz1, hz2'⟩
  · intro a ha b hb
    exact hprod (mk_mem_prod ha.1.2 hb.2)

/-- The chart equivalence for a lifted regular point. -/
def liftEqv {d k m : ℕ} (j : Fin (d + 1)) (e : Fin d ≃ Fin k ⊕ Fin m) :
    Fin (d + 1) ≃ Fin k ⊕ Fin (m + 1) :=
  (eqvAt j).trans ((Equiv.sumCongr e (Equiv.refl (Fin 1))).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))

lemma c1_liftEqv {d k m : ℕ} (j : Fin (d + 1)) (e : Fin d ≃ Fin k ⊕ Fin m)
    (z : Fin (d + 1) → ℂ) : c1 (liftEqv j e) z = c1 e (Fin.removeNth j z) := by
  funext i
  simp [c1, liftEqv, Fin.removeNth]

lemma c2_liftEqv {d k m : ℕ} (j : Fin (d + 1)) (e : Fin d ≃ Fin k ⊕ Fin m)
    (z : Fin (d + 1) → ℂ) : c2 (liftEqv j e) z = Fin.snoc (c2 e (Fin.removeNth j z)) (z j) := by
  funext r
  induction r using Fin.lastCases with
  | last => simp [c2, liftEqv, finSumFinEquiv_symm_last]
  | cast i =>
    simp only [Fin.snoc_castSucc]
    have : finSumFinEquiv.symm (Fin.castSucc i : Fin (m + 1)) = Sum.inl i :=
      finSumFinEquiv_symm_apply_castAdd i
    simp [c2, liftEqv, Fin.removeNth, this]

/-- **Lifting regular points through a holomorphic graph.** -/
lemma isRegularPointOfDim_lift {d k : ℕ} (j : Fin (d + 1)) {A : Set (Fin d → ℂ)}
    {X : Set (Fin (d + 1) → ℂ)} {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω) {D : Set ℂ}
    (hD : IsOpen D) {φ : (Fin d → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφD : ∀ w ∈ Ω, φ w ∈ D)
    (hX : ∀ w ∈ Ω, ∀ s ∈ D, Fin.insertNth j s w ∈ X ↔ (w ∈ A ∧ s = φ w))
    {w₀ : Fin d → ℂ} (hw₀ : w₀ ∈ Ω) (hreg : IsRegularPointOfDim A w₀ k) :
    IsRegularPointOfDim X (Fin.insertNth j (φ w₀) w₀) k := by
  obtain ⟨m, e, U', U'', g, hU', hU'', hw1, hw2, hg, hgraph, hbox, hmaps⟩ :=
    isRegularPointOfDim_shrink hreg hΩ hw₀
  have hw₀A : w₀ ∈ A := hreg.1
  set eX := liftEqv j e with heX
  set UX'' : Set (Fin (m + 1) → ℂ) := {v | Fin.init v ∈ U'' ∧ v (Fin.last m) ∈ D} with hUX''
  set gX : (Fin k → ℂ) → (Fin (m + 1) → ℂ) :=
    fun a => Fin.snoc (g a) (φ (asm e a (g a))) with hgX
  have hasmΩ : ∀ a ∈ U', asm e a (g a) ∈ Ω := fun a ha => hbox a ha _ (hmaps a ha)
  rw [isRegularPointOfDim_iff]
  refine ⟨?_, m + 1, eX, U', UX'', gX, hU', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX w₀ hw₀ (φ w₀) (hφD w₀ hw₀)]; exact ⟨hw₀A, rfl⟩
  · refine (hU''.preimage ?_).inter (hD.preimage (continuous_apply _))
    unfold Fin.init; fun_prop
  · rw [heX, c1_liftEqv]; simpa [Fin.removeNth] using hw1
  · rw [heX, c2_liftEqv]
    refine ⟨?_, ?_⟩
    · rw [Fin.init_snoc]; simpa [Fin.removeNth] using hw2
    · rw [Fin.snoc_last]; simpa using hφD w₀ hw₀
  · rw [differentiableOn_pi]
    intro r
    induction r using Fin.lastCases with
    | last =>
      simp only [hgX, Fin.snoc_last]
      intro a ha
      have h1 : DifferentiableWithinAt ℂ (fun a => asm e a (g a)) U' a := by
        have := (differentiable_asm e) (a, g a)
        exact this.comp_differentiableWithinAt a
          ((differentiableWithinAt_id).prodMk (hg a ha))
      exact ((hφ _ (hasmΩ a ha)).differentiableAt (hΩ.mem_nhds (hasmΩ a ha))).comp_differentiableWithinAt
        a h1
    | cast i =>
      simp only [hgX, Fin.snoc_castSucc]
      exact (differentiableOn_pi.mp hg) i
  · intro z
    rw [heX, c1_liftEqv, c2_liftEqv]
    set w := Fin.removeNth j z with hw
    have hz : z = Fin.insertNth j (z j) w := by simp [hw, Fin.insertNth_eq_iff]
    simp only [hUX'', mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hgX]
    constructor
    · rintro ⟨hzX, h1, h2, h3⟩
      have hwΩ : w ∈ Ω := by rw [← asm_c1_c2 e w]; exact hbox _ h1 _ h2
      rw [hz] at hzX
      obtain ⟨hwA, hs⟩ := (hX w hwΩ (z j) h3).mp hzX
      have hgr := ((hgraph w).mp ⟨hwA, h1, h2⟩).2
      refine ⟨h1, ?_⟩
      rw [← hgr, asm_c1_c2, ← hs]
    · rintro ⟨h1, h2⟩
      have h2' := Fin.snoc_injective2 h2
      obtain ⟨hc2, hs⟩ := h2'
      have hc2' : c2 e w ∈ U'' := by rw [hc2]; exact hmaps _ h1
      have hwA : w ∈ A := ((hgraph w).mpr ⟨h1, hc2⟩).1
      have hwΩ : w ∈ Ω := by rw [← asm_c1_c2 e w]; exact hbox _ h1 _ hc2'
      have hsφ : z j = φ w := by rw [hs, ← hc2, asm_c1_c2]
      refine ⟨?_, h1, hc2', by rw [hsφ]; exact hφD w hwΩ⟩
      rw [hz]
      exact (hX w hwΩ (z j) (by rw [hsφ]; exact hφD w hwΩ)).mpr ⟨hwA, hsφ⟩

end LeblSCV.Dev

-- ===== Lines =====

/-! Holomorphic functions restricted to complex lines; identity theorem; directional
derivatives. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Directional derivative. -/
noncomputable def dirDeriv (v : E) (f : E → ℂ) : E → ℂ := fun z => fderiv ℂ f z v

lemma differentiableOn_dirDeriv_iterate [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (v : E) (k : ℕ) :
    DifferentiableOn ℂ ((dirDeriv v)^[k] f) U := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact differentiableOn_fderiv_apply hU ih v

omit [NormedSpace ℂ E] in
lemma eventuallyEq_iteratedDeriv {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp only [iteratedDeriv_succ]; exact ih.deriv

lemma hasDerivAt_line {U : Set E} (hU : IsOpen U) {h : E → ℂ} (hh : DifferentiableOn ℂ h U)
    {x v : E} {t : ℂ} (ht : x + t • v ∈ U) :
    HasDerivAt (fun t : ℂ => h (x + t • v)) (dirDeriv v h (x + t • v)) t := by
  have h1 : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((hh _ ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t h1

lemma iteratedDeriv_line [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {x v : E}
    (k : ℕ) : ∀ {h : E → ℂ}, DifferentiableOn ℂ h U → ∀ {t : ℂ}, x + t • v ∈ U →
      iteratedDeriv k (fun t : ℂ => h (x + t • v)) =ᶠ[𝓝 t]
        fun t => ((dirDeriv v)^[k] h) (x + t • v) := by
  have hT : IsOpen {t : ℂ | x + t • v ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  induction k with
  | zero => intro h _ t _; simp
  | succ k ih =>
    intro h hh t ht
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℂ => h (x + t • v)) =ᶠ[𝓝 t]
        fun t => dirDeriv v h (x + t • v) := by
      filter_upwards [hT.mem_nhds ht] with s hs using (hasDerivAt_line hU hh hs).deriv
    have h2 := eventuallyEq_iteratedDeriv hd k
    have h3 := ih (differentiableOn_fderiv_apply hU hh v) ht
    refine h2.trans (h3.trans ?_)
    filter_upwards with s
    rw [Function.iterate_succ_apply]
    rfl

/-- If all directional derivatives along `v` vanish at `x`, then `f` vanishes on the line
through `x` in direction `v`, near `x`. -/
lemma eventually_line_zero_of_dirDeriv [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) {x v : E} (hx : x ∈ U)
    (h0 : ∀ k, ((dirDeriv v)^[k] f) x = 0) : ∀ᶠ t in 𝓝 (0 : ℂ), f (x + t • v) = 0 := by
  have hT : IsOpen {t : ℂ | x + t • v ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0T : (0 : ℂ) ∈ {t : ℂ | x + t • v ∈ U} := by simpa using hx
  have hg : AnalyticAt ℂ (fun t : ℂ => f (x + t • v)) 0 := by
    have : DifferentiableOn ℂ (fun t : ℂ => f (x + t • v)) {t : ℂ | x + t • v ∈ U} :=
      fun t ht => (hasDerivAt_line hU hf ht).differentiableAt.differentiableWithinAt
    exact this.analyticAt (hT.mem_nhds h0T)
  rw [← analyticOrderAt_eq_top]
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
  intro i _
  have := (iteratedDeriv_line (x := x) (v := v) hU i hf (t := 0) (by simpa using hx)).self_of_nhds
  rw [this]
  simpa using h0 i

/-- Identity theorem along a segment: if `f` is holomorphic on a convex open set and vanishes
near `x` on the line in direction `w - x`, then `f w = 0`. -/
lemma eq_zero_of_line_eventually_zero {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) {x w : E} (hx : x ∈ U) (hw : w ∈ U)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), f (x + t • (w - x)) = 0) : f w = 0 := by
  set T : Set ℂ := {t : ℂ | x + t • (w - x) ∈ U} with hTdef
  have hT : IsOpen T := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hTc : IsPreconnected T := by
    have : Convex ℝ T := by
      intro a ha b hb α β hα hβ hαβ
      simp only [hTdef, mem_setOf_eq] at ha hb ⊢
      have := hUc ha hb hα hβ hαβ
      convert this using 1
      rw [add_smul, smul_assoc, smul_assoc]
      have hx' : α • x + β • x = x := by rw [← add_smul, hαβ, one_smul]
      rw [smul_add, smul_add]
      nth_rewrite 1 [← hx']
      abel
    exact this.isPreconnected
  have h0T : (0 : ℂ) ∈ T := by simpa [hTdef] using hx
  have h1T : (1 : ℂ) ∈ T := by simpa [hTdef] using hw
  have hg : AnalyticOnNhd ℂ (fun t : ℂ => f (x + t • (w - x))) T := by
    have : DifferentiableOn ℂ (fun t : ℂ => f (x + t • (w - x))) T :=
      fun t ht => (hasDerivAt_line hU hf ht).differentiableAt.differentiableWithinAt
    exact this.analyticOnNhd hT
  have := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hTc h0T
    (h.filter_mono nhdsWithin_le_nhds).frequently h1T
  simpa using this

end LeblSCV.Dev

-- ===== RegDense =====

/-! Lemma 6.5.10: regular points of a subvariety are dense. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

lemma isRegularPointOfDim_zero_dim {A : Set (Fin 0 → ℂ)} {p : Fin 0 → ℂ} (hp : p ∈ A) :
    IsRegularPointOfDim A p 0 := by
  rw [isRegularPointOfDim_iff]
  refine ⟨hp, 0, (Equiv.sumEmpty (Fin 0) (Fin 0)).symm, univ, univ, fun _ => 0, isOpen_univ, isOpen_univ,
    trivial, trivial, differentiableOn_const _, fun z => ?_⟩
  have hz : z = p := Subsingleton.elim _ _
  subst hz
  simp only [mem_univ, and_true, true_and, hp, true_iff]
  exact Subsingleton.elim _ _

lemma isRegularPointOfDim_full {n : ℕ} {A : Set (Fin n → ℂ)} {p : Fin n → ℂ} {r : ℝ}
    (hr : 0 < r) (hB : ball p r ⊆ A) : IsRegularPointOfDim A p n := by
  rw [isRegularPointOfDim_iff]
  set e : Fin n ≃ Fin n ⊕ Fin 0 := (Equiv.sumEmpty (Fin n) (Fin 0)).symm with he
  have hc1 : ∀ z, c1 e z = z := fun z => by funext i; simp [c1, he]
  refine ⟨hB (mem_ball_self hr), 0, e, ball p r, univ, fun _ => 0, isOpen_ball, isOpen_univ,
    by rw [hc1]; exact mem_ball_self hr, trivial, differentiableOn_const _, fun z => ?_⟩
  rw [hc1]
  constructor
  · rintro ⟨-, h, -⟩; exact ⟨h, Subsingleton.elim _ _⟩
  · rintro ⟨h, -⟩; exact ⟨hB h, h, trivial⟩

/-- Core of Lemma 6.5.10: near every point of a subvariety there is a regular point. -/
theorem exists_regular_near : ∀ (d : ℕ) {U A : Set (Fin d → ℂ)}, IsSubvariety U A →
    ∀ p ∈ A, ∀ V ∈ 𝓝 p, ∃ q ∈ A ∩ V, ∃ k, IsRegularPointOfDim A q k := by
  intro d
  induction d with
  | zero =>
    intro U A _ p hp V hV
    exact ⟨p, ⟨hp, mem_of_mem_nhds hV⟩, 0, isRegularPointOfDim_zero_dim hp⟩
  | succ d ih =>
    intro U X hX p hp V hV
    obtain ⟨hUo, hXU, hloc⟩ := hX
    obtain ⟨W, hWo, hpW, hWU, 𝓕, h𝓕d, h𝓕eq⟩ := hloc p (hXU hp)
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hpW) hV)
    set B := ball p r with hBdef
    have hBW : B ⊆ W := fun z hz => (hrB hz).1
    have hBV : B ⊆ V := fun z hz => (hrB hz).2
    have hXB : ∀ z ∈ B, z ∈ X ↔ ∀ f ∈ 𝓕, f z = 0 := by
      intro z hz
      have := Set.ext_iff.mp h𝓕eq z
      simp only [mem_inter_iff, mem_setOf_eq] at this
      constructor
      · intro hzX; exact (this.mp ⟨hBW hz, hzX⟩).2
      · intro h; exact (this.mpr ⟨hBW hz, h⟩).2
    by_cases hall : ∀ f ∈ 𝓕, ∀ z ∈ B, f z = 0
    · refine ⟨p, ⟨hp, mem_of_mem_nhds hV⟩, d + 1, isRegularPointOfDim_full hr ?_⟩
      intro z hz
      exact (hXB z hz).mpr (fun f hf => hall f hf z hz)
    push Not at hall
    obtain ⟨f, hf𝓕, w, hwB, hfw⟩ := hall
    have hfB : DifferentiableOn ℂ f B := (h𝓕d f hf𝓕).mono hBW
    set v := w - p with hv
    have hline : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), f (p + t • v) = 0 := by
      intro h
      exact hfw (eq_zero_of_line_eventually_zero isOpen_ball (convex_ball p r) hfB
        (mem_ball_self hr) hwB h)
    have hP : ∃ N, ∃ x ∈ X ∩ B, ((dirDeriv v)^[N] f) x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hline (eventually_line_zero_of_dirDeriv isOpen_ball hfB (mem_ball_self hr)
        (fun k => hcon k p ⟨hp, mem_ball_self hr⟩))
    classical
    set N := Nat.find hP with hNdef
    obtain ⟨x₁, hx₁, hNx₁⟩ := Nat.find_spec hP
    rw [← hNdef] at hNx₁
    have hmin : ∀ k < N, ∀ x ∈ X ∩ B, ((dirDeriv v)^[k] f) x = 0 := by
      intro k hk x hx
      by_contra hne
      exact Nat.find_min hP hk ⟨x, hx, hne⟩
    have hN0 : N ≠ 0 := by
      intro h0
      rw [h0] at hNx₁
      exact hNx₁ ((hXB x₁ hx₁.2).mp hx₁.1 f hf𝓕)
    set ψ := (dirDeriv v)^[N - 1] f with hψ
    have hψd : DifferentiableOn ℂ ψ B := differentiableOn_dirDeriv_iterate isOpen_ball hfB v _
    have hψX : ∀ x ∈ X ∩ B, ψ x = 0 := fun x hx => hmin (N - 1) (by omega) x hx
    have hψ' : fderiv ℂ ψ x₁ ≠ 0 := by
      intro h0
      apply hNx₁
      have : N = (N - 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
      show fderiv ℂ ψ x₁ v = 0
      rw [h0]; rfl
    obtain ⟨j, δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ :=
      exists_graph_of_fderiv_ne isOpen_ball hx₁.2 hψd (hψX x₁ hx₁) hψ'
    set Ω := ball (Fin.removeNth j x₁) δ with hΩ
    set D := ball (x₁ j) ε with hD
    set Φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w => Fin.insertNth j (φ w) w with hΦ
    have hΦB : ∀ w ∈ Ω, Φ w ∈ B := fun w hw => hbox w hw _ (ball_subset_closedBall (hφb w hw))
    have hΦd : DifferentiableOn ℂ Φ Ω := by
      have hlin : Differentiable ℂ (fun p : (Fin d → ℂ) × ℂ =>
          (Fin.insertNth j p.2 p.1 : Fin (d + 1) → ℂ)) :=
        (split j).symm.differentiable
      intro w hw
      exact (hlin (w, φ w)).comp_differentiableWithinAt w
        (differentiableWithinAt_id.prodMk (hφd w hw))
    set A : Set (Fin d → ℂ) := {w | w ∈ Ω ∧ Φ w ∈ X} with hA
    have hAsub : IsSubvariety Ω A := by
      refine ⟨isOpen_ball, fun w hw => hw.1, fun q hq => ⟨Ω, isOpen_ball, hq, subset_rfl,
        (fun f => f ∘ Φ) '' 𝓕, ?_, ?_⟩⟩
      · rintro _ ⟨f', hf', rfl⟩
        intro w hw
        exact ((h𝓕d f' hf') _ (hBW (hΦB w hw))).comp w (hΦd w hw) (fun y hy => hBW (hΦB y hy))
      · ext w
        simp only [mem_inter_iff, mem_setOf_eq, hA, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Function.comp_apply]
        constructor
        · rintro ⟨hw, -, hwX⟩; exact ⟨hw, (hXB _ (hΦB w hw)).mp hwX⟩
        · rintro ⟨hw, h⟩; exact ⟨hw, hw, (hXB _ (hΦB w hw)).mpr h⟩
    have hx₁eq : x₁ j = φ (Fin.removeNth j x₁) := by
      have h1 := hiff (Fin.removeNth j x₁) (mem_ball_self hδ) (x₁ j) (mem_ball_self hε)
      have h2 : Fin.insertNth j (x₁ j) (Fin.removeNth j x₁) = x₁ := by
        simp [Fin.insertNth_eq_iff]
      rw [h2] at h1
      exact h1.mp (hψX x₁ hx₁)
    have hx₁A : Fin.removeNth j x₁ ∈ A := by
      refine ⟨mem_ball_self hδ, ?_⟩
      have h2 : Fin.insertNth j (x₁ j) (Fin.removeNth j x₁) = x₁ := by
        simp [Fin.insertNth_eq_iff]
      show Fin.insertNth j (φ (Fin.removeNth j x₁)) (Fin.removeNth j x₁) ∈ X
      rw [← hx₁eq, h2]; exact hx₁.1
    obtain ⟨wr, ⟨hwrA, -⟩, k, hreg⟩ := ih hAsub _ hx₁A Ω (isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hXΩ : ∀ w ∈ Ω, ∀ s ∈ D, Fin.insertNth j s w ∈ X ↔ (w ∈ A ∧ s = φ w) := by
      intro w hw s hs
      constructor
      · intro hX'
        have hB' : Fin.insertNth j s w ∈ B := hbox w hw s (ball_subset_closedBall hs)
        have hs' : s = φ w := (hiff w hw s hs).mp (hψX _ ⟨hX', hB'⟩)
        refine ⟨⟨hw, ?_⟩, hs'⟩
        show Fin.insertNth j (φ w) w ∈ X
        rw [← hs']; exact hX'
      · rintro ⟨hwA, rfl⟩; exact hwA.2
    have hlift := isRegularPointOfDim_lift j isOpen_ball isOpen_ball hφd hφb hXΩ hwrA.1 hreg
    exact ⟨Φ wr, ⟨hwrA.2, hBV (hΦB wr hwrA.1)⟩, k, hlift⟩

/-- Regular points of a fixed dimension form a relatively open set: the same chart works. -/
lemma exists_open_regular_nbhd {n k : ℕ} {X : Set (Fin n → ℂ)} {q : Fin n → ℂ}
    (hq : IsRegularPointOfDim X q k) :
    ∃ O : Set (Fin n → ℂ), IsOpen O ∧ q ∈ O ∧ ∀ z ∈ O ∩ X, IsRegularPointOfDim X z k := by
  obtain ⟨hqX, m, e, U', U'', g, hU', hU'', h1, h2, hg, hgraph⟩ := isRegularPointOfDim_iff.mp hq
  refine ⟨{z | c1 e z ∈ U' ∧ c2 e z ∈ U''}, ?_, ⟨h1, h2⟩, ?_⟩
  · exact (hU'.preimage (continuous_c1 e)).inter (hU''.preimage (continuous_c2 e))
  · rintro z ⟨⟨hz1, hz2⟩, hzX⟩
    exact isRegularPointOfDim_iff.mpr ⟨hzX, m, e, U', U'', g, hU', hU'', hz1, hz2, hg, hgraph⟩

/-- **Lemma 6.5.10** (Lebl). -/
theorem regularPoints_nonempty_open_dense' {n : ℕ} {U X : Set (Fin n → ℂ)}
    (hX : IsSubvariety U X) :
    (X.Nonempty → (regularPoints X).Nonempty) ∧
      (∃ O : Set (Fin n → ℂ), IsOpen O ∧ regularPoints X = O ∩ X) ∧
      X ⊆ closure (regularPoints X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, ⟨-, -⟩, k, hk⟩ := exists_regular_near n hX p hp univ univ_mem
    exact ⟨q, k, hk⟩
  · classical
    choose O hO hqO hOreg using fun (q : regularPoints X) =>
      exists_open_regular_nbhd q.2.choose_spec
    refine ⟨⋃ q : regularPoints X, O q, isOpen_iUnion hO, ?_⟩
    ext z
    constructor
    · intro hz
      exact ⟨mem_iUnion.mpr ⟨⟨z, hz⟩, hqO ⟨z, hz⟩⟩, hz.choose_spec.1⟩
    · rintro ⟨hzO, hzX⟩
      obtain ⟨q, hq⟩ := mem_iUnion.mp hzO
      exact ⟨_, hOreg q z ⟨hq, hzX⟩⟩
  · intro p hp
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨q, ⟨hqX, hqV⟩, k, hk⟩ := exists_regular_near n hX p hp V hV
    exact ⟨q, hqV, k, hk⟩

end LeblSCV.Dev

-- ===== Hyper =====

/-! Hypervarieties: a hypervariety contained in a smooth hypersurface near a point coincides
with it there (so the point is regular). -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

/-- Identity theorem on a ball: vanishing on a nonempty open subset forces vanishing. -/
lemma eqOn_zero_ball_of_open {n : ℕ} {c : Fin n → ℂ} {R : ℝ} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (ball c R)) {O : Set (Fin n → ℂ)} (hO : IsOpen O)
    (hOne : O.Nonempty) (hOsub : O ⊆ ball c R) (h0 : ∀ z ∈ O, g z = 0) :
    ∀ z ∈ ball c R, g z = 0 := by
  obtain ⟨o, ho⟩ := hOne
  intro w hw
  refine eq_zero_of_line_eventually_zero isOpen_ball (convex_ball c R) hg (hOsub ho) hw ?_
  have hc : Continuous (fun t : ℂ => o + t • (w - o)) := by fun_prop
  have : (fun t : ℂ => o + t • (w - o)) ⁻¹' O ∈ 𝓝 (0 : ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds ho)
  filter_upwards [this] with t ht using h0 _ ht

/-- Pulling a subvariety back along a holomorphic graph gives a subvariety. -/
lemma isSubvariety_graph_pullback {d : ℕ} {X W : Set (Fin (d + 1) → ℂ)} (hWo : IsOpen W)
    {𝓕 : Set ((Fin (d + 1) → ℂ) → ℂ)} (h𝓕d : ∀ f ∈ 𝓕, DifferentiableOn ℂ f W)
    (hXW : ∀ z ∈ W, z ∈ X ↔ ∀ f ∈ 𝓕, f z = 0) (j : Fin (d + 1)) {Ω : Set (Fin d → ℂ)}
    (hΩ : IsOpen Ω) {φ : (Fin d → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hΦW : ∀ w ∈ Ω, Fin.insertNth j (φ w) w ∈ W) :
    IsSubvariety Ω {w | w ∈ Ω ∧ Fin.insertNth j (φ w) w ∈ X} := by
  set Φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w => Fin.insertNth j (φ w) w with hΦ
  have hΦd : DifferentiableOn ℂ Φ Ω := by
    have hlin : Differentiable ℂ (fun p : (Fin d → ℂ) × ℂ =>
        (Fin.insertNth j p.2 p.1 : Fin (d + 1) → ℂ)) :=
      (split j).symm.differentiable
    intro w hw
    exact (hlin (w, φ w)).comp_differentiableWithinAt w
      (differentiableWithinAt_id.prodMk (hφ w hw))
  refine ⟨hΩ, fun w hw => hw.1, fun q hq => ⟨Ω, hΩ, hq, subset_rfl,
    (fun f => f ∘ Φ) '' 𝓕, ?_, ?_⟩⟩
  · rintro _ ⟨f', hf', rfl⟩
    intro w hw
    exact DifferentiableWithinAt.comp (f := Φ) (t := W) w ((h𝓕d f' hf') _ (hΦW w hw))
      (hΦd w hw) (fun y hy => hΦW y hy)
  · ext w
    simp only [mem_inter_iff, mem_setOf_eq, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Function.comp_apply]
    constructor
    · rintro ⟨hw, -, hwX⟩; exact ⟨hw, (hXW _ (hΦW w hw)).mp hwX⟩
    · rintro ⟨hw, h⟩; exact ⟨hw, hw, (hXW _ (hΦW w hw)).mpr h⟩

/-- A regular point of `A ⊆ ℂ^d` of full dimension `d` has a neighbourhood inside `A`. -/
lemma exists_open_of_isRegularPointOfDim_full {d : ℕ} {A : Set (Fin d → ℂ)} {w : Fin d → ℂ}
    (h : IsRegularPointOfDim A w d) : ∃ O : Set (Fin d → ℂ), IsOpen O ∧ w ∈ O ∧ O ⊆ A := by
  obtain ⟨hw, m, e, U', U'', g, hU', hU'', h1, h2, hg, hgraph⟩ := isRegularPointOfDim_iff.mp h
  have hm : m = 0 := by
    have := Fintype.card_congr e
    simp at this; omega
  subst hm
  refine ⟨{z | c1 e z ∈ U'}, hU'.preimage (continuous_c1 e), h1, fun z hz => ?_⟩
  have hz2 : c2 e z ∈ U'' := by
    rw [Subsingleton.elim (c2 e z) (c2 e w)]; exact h2
  exact ((hgraph z).mpr ⟨hz, Subsingleton.elim _ _⟩).1

/-- **Hypervariety inside a smooth hypersurface.** If `X` is a subvariety of pure codimension 1,
`x ∈ X`, and near `x` the set `X` is contained in the zero set of a holomorphic `h` with
`dh(x) ≠ 0`, then near `x` the set `X` is exactly that zero set; in particular `x` is a regular
point. -/
theorem hyper_eq_zeroSet {d : ℕ} {U X : Set (Fin (d + 1) → ℂ)} (hX : IsSubvariety U X)
    (hpure : IsPureCodim X 1) {x : Fin (d + 1) → ℂ} (hx : x ∈ X) {N : Set (Fin (d + 1) → ℂ)}
    (hN : IsOpen N) (hxN : x ∈ N) {h : (Fin (d + 1) → ℂ) → ℂ} (hh : DifferentiableOn ℂ h N)
    (hXh : ∀ z ∈ X ∩ N, h z = 0) (hd : fderiv ℂ h x ≠ 0) :
    IsRegularPointOfDim X x d ∧ ∃ N' : Set (Fin (d + 1) → ℂ), IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧
      ∀ z ∈ N', z ∈ X ↔ h z = 0 := by
  obtain ⟨hUo, hXU, hloc⟩ := hX
  obtain ⟨W, hWo, hxW, hWU, 𝓕, h𝓕d, h𝓕eq⟩ := hloc x (hXU hx)
  have hXW : ∀ z ∈ W, z ∈ X ↔ ∀ f ∈ 𝓕, f z = 0 := by
    intro z hz
    have := Set.ext_iff.mp h𝓕eq z
    simp only [mem_inter_iff, mem_setOf_eq] at this
    exact ⟨fun hzX => (this.mp ⟨hz, hzX⟩).2, fun h' => (this.mpr ⟨hz, h'⟩).2⟩
  obtain ⟨j, δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ :=
    exists_graph_of_fderiv_ne (hN.inter hWo) ⟨hxN, hxW⟩ (hh.mono inter_subset_left)
      (hXh x ⟨hx, hxN⟩) hd
  set Ω := ball (Fin.removeNth j x) δ with hΩ
  set D := ball (x j) ε with hD
  set Φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w => Fin.insertNth j (φ w) w with hΦ
  have hΦNW : ∀ w ∈ Ω, Φ w ∈ N ∩ W := fun w hw => hbox w hw _ (ball_subset_closedBall (hφb w hw))
  set A : Set (Fin d → ℂ) := {w | w ∈ Ω ∧ Φ w ∈ X} with hA
  have hAsub : IsSubvariety Ω A :=
    isSubvariety_graph_pullback hWo h𝓕d hXW j isOpen_ball hφd (fun w hw => (hΦNW w hw).2)
  have hx_eq : Fin.insertNth j (x j) (Fin.removeNth j x) = x := by simp [Fin.insertNth_eq_iff]
  have hx₁eq : x j = φ (Fin.removeNth j x) := by
    have h1 := hiff (Fin.removeNth j x) (mem_ball_self hδ) (x j) (mem_ball_self hε)
    rw [hx_eq] at h1
    exact h1.mp (hXh x ⟨hx, hxN⟩)
  have hxA : Fin.removeNth j x ∈ A := by
    refine ⟨mem_ball_self hδ, ?_⟩
    show Fin.insertNth j (φ (Fin.removeNth j x)) (Fin.removeNth j x) ∈ X
    rw [← hx₁eq, hx_eq]; exact hx
  have hXΩ : ∀ w ∈ Ω, ∀ s ∈ D, Fin.insertNth j s w ∈ X ↔ (w ∈ A ∧ s = φ w) := by
    intro w hw s hs
    constructor
    · intro hX'
      have hB' : Fin.insertNth j s w ∈ N ∩ W := hbox w hw s (ball_subset_closedBall hs)
      have hs' : s = φ w := (hiff w hw s hs).mp (hXh _ ⟨hX', hB'.1⟩)
      refine ⟨⟨hw, ?_⟩, hs'⟩
      show Fin.insertNth j (φ w) w ∈ X
      rw [← hs']; exact hX'
    · rintro ⟨hwA, rfl⟩; exact hwA.2
  -- `A` has an interior point
  obtain ⟨wr, ⟨hwrA, -⟩, k, hreg⟩ :=
    exists_regular_near d hAsub _ hxA Ω (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hlift := isRegularPointOfDim_lift j isOpen_ball isOpen_ball hφd hφb hXΩ hwrA.1 hreg
  have hk : k = d := by
    have := hpure _ k hlift
    push_cast at this; omega
  rw [hk] at hreg
  obtain ⟨O, hO, hwrO, hOA⟩ := exists_open_of_isRegularPointOfDim_full hreg
  -- hence `A = Ω`
  have hAΩ : ∀ w ∈ Ω, w ∈ A := by
    intro w hw
    refine ⟨hw, (hXW _ (hΦNW w hw).2).mpr fun f hf => ?_⟩
    have hfΦ : DifferentiableOn ℂ (f ∘ Φ) Ω := by
      have hlin : Differentiable ℂ (fun p : (Fin d → ℂ) × ℂ =>
          (Fin.insertNth j p.2 p.1 : Fin (d + 1) → ℂ)) :=
        (split j).symm.differentiable
      have hΦd : DifferentiableOn ℂ Φ Ω := by
        intro w hw
        exact (hlin (w, φ w)).comp_differentiableWithinAt w
          (differentiableWithinAt_id.prodMk (hφd w hw))
      intro w hw
      exact DifferentiableWithinAt.comp (f := Φ) (t := W) w ((h𝓕d f hf) _ (hΦNW w hw).2)
        (hΦd w hw) (fun y hy => (hΦNW y hy).2)
    refine eqOn_zero_ball_of_open hfΦ (hO.inter isOpen_ball) ⟨wr, hwrO, hwrA.1⟩
      inter_subset_right (fun z hz => ?_) w hw
    have hzA := hOA hz.1
    exact (hXW _ (hΦNW z hz.2).2).mp hzA.2 f hf
  have hxN' : x ∈ {z : Fin (d + 1) → ℂ | Fin.removeNth j z ∈ Ω ∧ z j ∈ D} :=
    ⟨mem_ball_self hδ, mem_ball_self hε⟩
  refine ⟨?_, {z : Fin (d + 1) → ℂ | Fin.removeNth j z ∈ Ω ∧ z j ∈ D}, ?_, hxN', ?_, ?_⟩
  · refine isRegularPointOfDim_of_graph hx j hφd hφb ?_ hδ hε
    intro w hw s hs
    rw [hXΩ w hw s hs]
    exact ⟨fun h' => h'.2, fun h' => ⟨hAΩ w hw, h'⟩⟩
  · have h1 : Continuous (fun z : Fin (d + 1) → ℂ => Fin.removeNth j z) := by
      unfold Fin.removeNth; fun_prop
    exact IsOpen.inter (s := {z : Fin (d + 1) → ℂ | Fin.removeNth j z ∈ Ω})
      (t := {z : Fin (d + 1) → ℂ | z j ∈ D}) (isOpen_ball.preimage h1)
      (isOpen_ball.preimage (continuous_apply j))
  · rintro z ⟨hz1, hz2⟩
    have : z = Fin.insertNth j (z j) (Fin.removeNth j z) := by simp [Fin.insertNth_eq_iff]
    rw [this]
    exact (hbox _ hz1 _ (ball_subset_closedBall hz2)).1
  · rintro z ⟨hz1, hz2⟩
    have hz : z = Fin.insertNth j (z j) (Fin.removeNth j z) := by simp [Fin.insertNth_eq_iff]
    rw [hz, hXΩ _ hz1 _ hz2, hiff _ hz1 _ hz2]
    exact ⟨fun h' => h'.2, fun h' => ⟨hAΩ _ hz1, h'⟩⟩

end LeblSCV.Dev

-- ===== Hankel =====

/-! Hankel determinants of power sums detect the number of distinct roots. -/

open Matrix

namespace LeblSCV.Dev

/-- The `D × D` Hankel matrix of power sums of a multiset. -/
noncomputable def hankel (D : ℕ) (Z : Multiset ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => (Z.map (· ^ ((i : ℕ) + j))).sum

lemma hankel_eq (D : ℕ) (Z : Multiset ℂ) (hle : Z.toFinset.card ≤ D) :
    ∃ v w : Fin D → ℂ, hankel D Z = (vandermonde v)ᵀ * diagonal w * vandermonde v ∧
      (∀ k : Fin D, Z.toFinset.card ≤ k → w k = 0) ∧
      (∀ k : Fin D, (k : ℕ) < Z.toFinset.card → w k ≠ 0) ∧
      (Z.toFinset.card = D → Function.Injective v) := by
  classical
  set S := Z.toFinset with hS
  set s := S.card with hs
  let b : Fin D → ℂ := fun k => if h : (k : ℕ) < s then (S.equivFin.symm ⟨k, h⟩ : ℂ) else 0
  let w : Fin D → ℂ := fun k => if h : (k : ℕ) < s then (Z.count (b k) : ℂ) else 0
  refine ⟨b, w, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [hankel, of_apply, mul_apply, transpose_apply, vandermonde_apply, diagonal_apply,
      mul_ite, mul_zero]
    -- RHS: ∑ k, (b k ^ i * w k) * b k ^ j
    rw [Finset.sum_multiset_map_count]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    -- reindex the sum over `S` by `Fin s`
    have h1 : ∑ x ∈ S, (Z.count x : ℂ) * x ^ ((i : ℕ) + j) =
        ∑ k : Fin s, (Z.count (S.equivFin.symm k : ℂ) : ℂ) * (S.equivFin.symm k : ℂ) ^ ((i : ℕ) + j) := by
      rw [← Finset.sum_coe_sort S]
      exact (Fintype.sum_equiv S.equivFin _ _ (fun x => by simp)).trans rfl
    have hsD : s ≤ D := hle
    have h2 : ∑ k : Fin D, b k ^ (i : ℕ) * w k * b k ^ (j : ℕ) =
        ∑ k : Fin s, (Z.count (S.equivFin.symm k : ℂ) : ℂ) * (S.equivFin.symm k : ℂ) ^ ((i : ℕ) + j) := by
      rw [← Fin.sum_congr' _ (Nat.add_sub_cancel' hsD), Fin.sum_univ_add]
      have hz : ∑ k : Fin (D - s), b (Fin.cast (Nat.add_sub_cancel' hsD) (Fin.natAdd s k)) ^ (i : ℕ) *
          w (Fin.cast (Nat.add_sub_cancel' hsD) (Fin.natAdd s k)) *
          b (Fin.cast (Nat.add_sub_cancel' hsD) (Fin.natAdd s k)) ^ (j : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [w]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((Fin.cast (Nat.add_sub_cancel' hsD) (Fin.castAdd (D - s) k) : Fin D) : ℕ) < s := by
        simp
      simp only [w, b, hk, dif_pos]
      simp only [Fin.coe_cast, Fin.coe_castAdd, Fin.eta]
      ring
    rw [← hS, h1, ← h2]
  · intro k hk
    simp [w, not_lt.mpr hk]
  · intro k hk
    simp only [w, hk, dif_pos]
    have hmem : b k ∈ Z := by
      have : b k ∈ S := by simp [b, hk]
      simpa [hS] using this
    exact_mod_cast (Multiset.count_pos.mpr hmem).ne'
  · intro hsD k l hkl
    have hk : (k : ℕ) < s := hsD ▸ k.2
    have hl : (l : ℕ) < s := hsD ▸ l.2
    simp only [b, hk, hl, dif_pos] at hkl
    have := S.equivFin.symm.injective (Subtype.ext hkl)
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-- **Hankel lemma.** If `Z` has fewer than `D` distinct elements, the Hankel determinant of its
power sums vanishes; if exactly `D`, it does not. -/
theorem det_hankel_eq_zero_iff (D : ℕ) (Z : Multiset ℂ) (hle : Z.toFinset.card ≤ D) :
    (hankel D Z).det = 0 ↔ Z.toFinset.card < D := by
  obtain ⟨v, w, hH, hw0, hw1, hinj⟩ := hankel_eq D Z hle
  rw [hH, det_mul, det_mul, det_transpose, det_diagonal]
  constructor
  · intro h0
    by_contra hlt
    have hEq : Z.toFinset.card = D := le_antisymm hle (not_lt.mp hlt)
    have hV : (vandermonde v).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (hinj hEq)
    have hW : ∏ k, w k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hw1 k (by omega)
    exact mul_ne_zero (mul_ne_zero hV hW) hV h0
  · intro hlt
    have : ∏ k, w k = 0 := Finset.prod_eq_zero (i := ⟨Z.toFinset.card, hlt⟩) (Finset.mem_univ _)
      (hw0 _ le_rfl)
    rw [this, mul_zero, zero_mul]

end LeblSCV.Dev

-- ===== Riemann =====

/-! Riemann extension theorem (bounded holomorphic functions extend across a hypersurface
`{Δ = 0}`). -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

/-- Zeros of a holomorphic function on a preconnected open set, not identically zero, in a compact
subset are finite. -/
lemma finite_zeros_of_isCompact {g : ℂ → ℂ} {V K : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hg : DifferentiableOn ℂ g V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hgz₀ : g z₀ ≠ 0) (hK : IsCompact K)
    (hKV : K ⊆ V) : {z | z ∈ K ∧ g z = 0}.Finite := by
  have hgan : AnalyticOnNhd ℂ g V := hg.analyticOnNhd hV
  by_contra hinf
  obtain ⟨a, ha, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (fun z hz => hz.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] a, g z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun z hz => hz.2
  have := hgan.eqOn_zero_of_preconnected_of_frequently_eq_zero hVc (hKV ha) hfreq
  exact hgz₀ (this hz₀)

/-- Removing finitely many bounded singularities. -/
lemma removable_finite {c : ℂ} {R M : ℝ} (K : Finset ℂ) :
    ∀ {φ : ℂ → ℂ}, DifferentiableOn ℂ φ (ball c R \ K) → (∀ s ∈ ball c R \ K, ‖φ s‖ ≤ M) →
      ∃ φ' : ℂ → ℂ, DifferentiableOn ℂ φ' (ball c R) ∧ EqOn φ' φ (ball c R \ K) := by
  induction K using Finset.induction_on with
  | empty =>
    intro φ hφ _
    exact ⟨φ, by simpa using hφ, fun _ _ => rfl⟩
  | insert a K haK ih =>
    intro φ hφ hb
    by_cases ha : a ∈ ball c R
    swap
    · have hset : ball c R \ ↑(insert a K) = ball c R \ ↑K := by
        ext z; simp only [mem_diff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim (fun h' => ha (h' ▸ h1)) h2⟩
      rw [hset] at hφ hb
      obtain ⟨φ', h1, h2⟩ := ih hφ hb
      exact ⟨φ', h1, by rw [hset]; exact h2⟩
    set s := ball c R \ ↑K with hs
    have hsopen : IsOpen s := isOpen_ball.sdiff K.finite_toSet.isClosed
    have has : a ∈ s := ⟨ha, by simpa using haK⟩
    have hsa : s \ {a} = ball c R \ ↑(insert a K) := by
      ext z; simp only [hs, mem_diff, mem_singleton_iff, Finset.coe_insert, mem_insert_iff,
        Finset.mem_coe]
      tauto
    have hd : DifferentiableOn ℂ φ (s \ {a}) := by rw [hsa]; exact hφ
    have hbdd : BddAbove (norm ∘ φ '' (s \ {a})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hb z (by rw [← hsa]; exact hz)
    set φ₁ := Function.update φ a (limUnder (𝓝[≠] a) φ) with hφ₁
    have hφ₁d : DifferentiableOn ℂ φ₁ s :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (hsopen.mem_nhds has) hd hbdd
    have hφ₁b : ∀ z ∈ s, ‖φ₁ z‖ ≤ M := by
      intro z hz
      by_cases hza : z = a
      · subst hza
        have hc : ContinuousAt φ₁ z := (hφ₁d z hz).differentiableAt (hsopen.mem_nhds hz)
          |>.continuousAt
        have ht : Tendsto φ₁ (𝓝[≠] z) (𝓝 (φ₁ z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto (ht.norm) ?_
        have hev : ∀ᶠ y in 𝓝[≠] z, y ∈ s := mem_nhdsWithin_of_mem_nhds (hsopen.mem_nhds hz)
        filter_upwards [hev, self_mem_nhdsWithin] with y hy hyz
        have hyz' : y ≠ z := hyz
        rw [hφ₁, Function.update_of_ne hyz']
        exact hb y (by rw [← hsa]; exact ⟨hy, hyz'⟩)
      · rw [hφ₁, Function.update_of_ne hza]
        exact hb z (by rw [← hsa]; exact ⟨hz, hza⟩)
    obtain ⟨φ', h1, h2⟩ := ih hφ₁d hφ₁b
    refine ⟨φ', h1, fun z hz => ?_⟩
    have hz' : z ∈ s := by rw [← hsa] at hz; exact hz.1
    have hza : z ≠ a := by rw [← hsa] at hz; exact hz.2
    rw [h2 hz', hφ₁, Function.update_of_ne hza]

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Local Riemann extension at a point. -/
lemma riemann_local {Ω : Set E} (hΩ : IsOpen Ω) {Δ F : E → ℂ} (hΔ : DifferentiableOn ℂ Δ Ω)
    (hΔne : ∀ y ∈ Ω, ¬ ∀ᶠ z in 𝓝 y, Δ z = 0)
    (hF : DifferentiableOn ℂ F {y | y ∈ Ω ∧ Δ y ≠ 0})
    (hFb : ∀ y ∈ Ω, ∃ V ∈ 𝓝 y, ∃ M, ∀ z ∈ V, z ∈ Ω → Δ z ≠ 0 → ‖F z‖ ≤ M)
    {y₀ : E} (hy₀ : y₀ ∈ Ω) :
    ∃ V₀ ∈ 𝓝 y₀, ∃ G : E → ℂ, DifferentiableOn ℂ G V₀ ∧ ∀ y ∈ V₀, Δ y ≠ 0 → G y = F y := by
  set Ω' : Set E := {y | y ∈ Ω ∧ Δ y ≠ 0} with hΩ'
  have hΩ'o : IsOpen Ω' := hΔ.continuousOn.isOpen_inter_preimage hΩ isOpen_ne
  obtain ⟨V, hV, M, hM⟩ := hFb y₀ hy₀
  obtain ⟨r₀, hr₀, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hy₀) hV)
  set B := ball y₀ r₀ with hBdef
  have hBΩ : B ⊆ Ω := fun z hz => (hB hz).1
  have hBV : B ⊆ V := fun z hz => (hB hz).2
  obtain ⟨w, hwB, hΔw⟩ : ∃ w ∈ B, Δ w ≠ 0 := by
    have := hΔne y₀ hy₀
    rw [Filter.not_eventually] at this
    obtain ⟨w, hw1, hw2⟩ := (this.and_eventually (isOpen_ball.mem_nhds (mem_ball_self hr₀))).exists
    exact ⟨w, hw2, hw1⟩
  set u := w - y₀ with hu
  have hline : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), Δ (y₀ + s • u) = 0 := fun h =>
    hΔw (eq_zero_of_line_eventually_zero isOpen_ball (convex_ball y₀ r₀) (hΔ.mono hBΩ)
      (mem_ball_self hr₀) hwB h)
  have hun : ‖u‖ < r₀ := by rw [hu, ← dist_eq_norm]; exact mem_ball.mp hwB
  have hlineB : ∀ s : ℂ, ‖s‖ ≤ 1 → y₀ + s • u ∈ B := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖s‖ * ‖u‖ ≤ 1 * ‖u‖ := by gcongr
      _ < r₀ := by linarith
  have hT : IsOpen {s : ℂ | y₀ + s • u ∈ B} :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hδan : AnalyticAt ℂ (fun s : ℂ => Δ (y₀ + s • u)) 0 := by
    have : DifferentiableOn ℂ (fun s : ℂ => Δ (y₀ + s • u)) {s : ℂ | y₀ + s • u ∈ B} :=
      fun s hs => (hasDerivAt_line hΩ hΔ (hBΩ hs)).differentiableAt.differentiableWithinAt
    exact this.analyticAt (hT.mem_nhds
      (show (0 : ℂ) ∈ {s : ℂ | y₀ + s • u ∈ B} by
        show y₀ + (0 : ℂ) • u ∈ B
        rw [zero_smul, add_zero]; exact mem_ball_self hr₀))
  have hne_ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Δ (y₀ + s • u) ≠ 0 :=
    hδan.eventually_eq_zero_or_eventually_ne_zero.resolve_left hline
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hne_ev)
  set ρ : ℝ := min (ρ₀ / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : 2 * ρ ≤ 1 := by rw [hρdef]; have := min_le_right (ρ₀ / 2) (1 / 2); linarith
  have hρρ₀ : ρ < ρ₀ := by rw [hρdef]; have := min_le_left (ρ₀ / 2) (1 / 2); linarith
  -- tube neighbourhoods
  have hcont : Continuous (fun q : E × ℂ => q.1 + q.2 • u) := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ closedBall (0 : ℂ) (2 * ρ), y + s • u ∈ B :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (P := fun y s => y + s • u ∈ B)
      (fun s hs => hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
        (hlineB s (by rw [mem_closedBall, dist_zero_right] at hs; linarith))))
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ sphere (0 : ℂ) ρ, y + s • u ∈ Ω' :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually (P := fun y s => y + s • u ∈ Ω')
      (fun s hs => by
        have hsn : ‖s‖ = ρ := by simpa using hs
        refine hcont.continuousAt.preimage_mem_nhds (hΩ'o.mem_nhds ⟨hBΩ (hlineB s (by linarith)), ?_⟩)
        refine hρ₀s s (by rw [mem_ball, dist_zero_right]; linarith) ?_
        intro h0; rw [h0] at hsn; simp at hsn; linarith)
  set V₀ := {y | (∀ s ∈ closedBall (0 : ℂ) (2 * ρ), y + s • u ∈ B) ∧
    (∀ s ∈ sphere (0 : ℂ) ρ, y + s • u ∈ Ω')} with hV₀
  have hV₀n : V₀ ∈ 𝓝 y₀ := h1.and h2
  set G : E → ℂ := fun y => (2 * π * I : ℂ)⁻¹ * ∮ s in C(0, ρ), s⁻¹ * F (y + s • u) with hG
  refine ⟨V₀, hV₀n, G, ?_, ?_⟩
  · -- holomorphy via differentiation under the integral
    set O : Set (E × ℂ) := {q | q.2 ≠ 0 ∧ q.1 + q.2 • u ∈ Ω'} with hO
    have hOo : IsOpen O := (isOpen_ne.preimage continuous_snd).inter (hΩ'o.preimage hcont)
    have hΦ : DifferentiableOn ℂ (fun q : E × ℂ => q.2⁻¹ * F (q.1 + q.2 • u)) O := by
      intro q hq
      refine DifferentiableWithinAt.mul ?_ ?_
      · exact (differentiableWithinAt_snd).inv hq.1
      · exact (((hF _ hq.2).differentiableAt (hΩ'o.mem_nhds hq.2)).comp q
          (by fun_prop : DifferentiableAt ℂ (fun q : E × ℂ => q.1 + q.2 • u) q)).differentiableWithinAt
    intro y hy
    have hsub : ∀ s ∈ sphere (0 : ℂ) ρ, (y, s) ∈ O := by
      intro s hs
      refine ⟨?_, hy.2 s hs⟩
      intro h0; simp only at h0; rw [h0] at hs; simp at hs; linarith
    exact ((differentiableAt_circleIntegral_param hOo hΦ hρ.le hsub).const_mul
      ((2 * π * I : ℂ)⁻¹)).differentiableWithinAt
  · intro y hy hΔy
    set φ : ℂ → ℂ := fun s => F (y + s • u) with hφ
    have hlineV : ∀ s : ℂ, s ∈ ball (0 : ℂ) (2 * ρ) → y + s • u ∈ B := fun s hs =>
      hy.1 s (ball_subset_closedBall hs)
    have hTV : IsOpen (ball (0 : ℂ) (2 * ρ)) := isOpen_ball
    have hδd : DifferentiableOn ℂ (fun s : ℂ => Δ (y + s • u)) (ball (0 : ℂ) (2 * ρ)) :=
      fun s hs => (hasDerivAt_line hΩ hΔ (hBΩ (hlineV s hs))).differentiableAt.differentiableWithinAt
    have hKfin := finite_zeros_of_isCompact hTV (convex_ball (0 : ℂ) (2 * ρ)).isPreconnected hδd
      (z₀ := 0) (by simpa using hρ) (by simpa using hΔy) (isCompact_closedBall (0 : ℂ) (3 / 2 * ρ))
      (closedBall_subset_ball (by linarith))
    set K := hKfin.toFinset with hK
    have hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) (3 / 2 * ρ) \ ↑K) := by
      intro s hs
      have hsB : y + s • u ∈ B := hlineV s (ball_subset_ball (by linarith) hs.1)
      have hΔs : Δ (y + s • u) ≠ 0 := by
        intro h0
        exact hs.2 (by rw [hK, Set.Finite.coe_toFinset]; exact ⟨ball_subset_closedBall hs.1, h0⟩)
      have hmem : y + s • u ∈ Ω' := ⟨hBΩ hsB, hΔs⟩
      exact (((hF _ hmem).differentiableAt (hΩ'o.mem_nhds hmem)).comp s
        (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => y + s • u) s)).differentiableWithinAt
    have hφb : ∀ s ∈ ball (0 : ℂ) (3 / 2 * ρ) \ ↑K, ‖φ s‖ ≤ M := by
      intro s hs
      have hsB : y + s • u ∈ B := hlineV s (ball_subset_ball (by linarith) hs.1)
      have hΔs : Δ (y + s • u) ≠ 0 := by
        intro h0
        exact hs.2 (by rw [hK, Set.Finite.coe_toFinset]; exact ⟨ball_subset_closedBall hs.1, h0⟩)
      exact hM _ (hBV hsB) (hBΩ hsB) hΔs
    obtain ⟨φ', hφ'd, hφ'eq⟩ := removable_finite K hφd hφb
    have hcb : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (3 / 2 * ρ) := closedBall_subset_ball (by linarith)
    have hcauchy := (hφ'd.mono hcb).circleIntegral_sub_inv_smul (mem_ball_self hρ)
    have hnotK : ∀ s ∈ sphere (0 : ℂ) ρ, s ∉ (K : Set ℂ) := by
      intro s hs hsK
      rw [hK, Set.Finite.coe_toFinset] at hsK
      exact (hy.2 s hs).2 hsK.2
    have h0K : (0 : ℂ) ∉ (K : Set ℂ) := by
      intro h0
      rw [hK, Set.Finite.coe_toFinset] at h0
      exact hΔy (by simpa using h0.2)
    have heqint : (∮ s in C(0, ρ), s⁻¹ * F (y + s • u)) = ∮ s in C(0, ρ), (s - 0)⁻¹ • φ' s := by
      refine circleIntegral.integral_congr hρ.le (fun s hs => ?_)
      simp only [sub_zero, smul_eq_mul]
      rw [hφ'eq ⟨hcb (sphere_subset_closedBall hs), hnotK s hs⟩]
    simp only [hG]
    rw [heqint, hcauchy, hφ'eq ⟨hcb (mem_closedBall_self hρ.le), h0K⟩]
    simp only [hφ, zero_smul, add_zero, smul_eq_mul]
    field_simp

/-- **Riemann extension theorem.** A holomorphic function on `Ω ∖ {Δ = 0}`, locally bounded
near `Ω`, extends holomorphically to `Ω`, provided `Δ` vanishes identically near no point. -/
theorem riemann_extension' {Ω : Set E} (hΩ : IsOpen Ω) {Δ F : E → ℂ}
    (hΔ : DifferentiableOn ℂ Δ Ω) (hΔne : ∀ y ∈ Ω, ¬ ∀ᶠ z in 𝓝 y, Δ z = 0)
    (hF : DifferentiableOn ℂ F {y | y ∈ Ω ∧ Δ y ≠ 0})
    (hFb : ∀ y ∈ Ω, ∃ V ∈ 𝓝 y, ∃ M, ∀ z ∈ V, z ∈ Ω → Δ z ≠ 0 → ‖F z‖ ≤ M) :
    ∃ G : E → ℂ, DifferentiableOn ℂ G Ω ∧ ∀ y ∈ Ω, Δ y ≠ 0 → G y = F y := by
  classical
  have hloc := fun (y : Ω) => riemann_local hΩ hΔ hΔne hF hFb y.2
  choose V hV G hG hGF using hloc
  set H : E → ℂ := fun y => if h : y ∈ Ω ∧ Δ y = 0 then G ⟨y, h.1⟩ y else F y with hH
  -- agreement of two local extensions at a point of `{Δ = 0}`
  have hagree : ∀ (a b : Ω) (y : E), V a ∈ 𝓝 y → V b ∈ 𝓝 y → y ∈ Ω → G a y = G b y := by
    intro a b y ha hb hyΩ
    have hca : ContinuousAt (G a) y := ((hG a) y (mem_of_mem_nhds ha)).differentiableAt ha
      |>.continuousAt
    have hcb : ContinuousAt (G b) y := ((hG b) y (mem_of_mem_nhds hb)).differentiableAt hb
      |>.continuousAt
    set S : Set E := {z | Δ z ≠ 0} with hS
    have : (𝓝[S] y).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_frequently]
      have := hΔne y hyΩ
      rw [Filter.not_eventually] at this
      exact this
    have hev : G a =ᶠ[𝓝[S] y] G b := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem (inter_mem ha hb) (hΩ.mem_nhds hyΩ)),
        self_mem_nhdsWithin] with z hz hzS
      rw [hGF a z hz.1.1 hzS, hGF b z hz.1.2 hzS]
    exact tendsto_nhds_unique (hca.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcb.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  refine ⟨H, ?_, ?_⟩
  · intro y₀ hy₀
    set a : Ω := ⟨y₀, hy₀⟩
    have hN : interior (V a) ∩ Ω ∈ 𝓝 y₀ :=
      inter_mem (interior_mem_nhds.mpr (hV a)) (hΩ.mem_nhds hy₀)
    have heq : H =ᶠ[𝓝 y₀] G a := by
      filter_upwards [isOpen_interior.inter hΩ |>.mem_nhds (mem_of_mem_nhds hN)] with y hy
      simp only [hH]
      split_ifs with h
      · exact hagree ⟨y, h.1⟩ a y (hV ⟨y, h.1⟩) (mem_interior_iff_mem_nhds.mp hy.1) hy.2
      · push Not at h
        exact (hGF a y (interior_subset hy.1) (h hy.2)).symm
    exact (((hG a) y₀ (mem_of_mem_nhds (hV a))).differentiableAt (hV a)).congr_of_eventuallyEq
      heq |>.differentiableWithinAt
  · intro y hy hΔy
    simp only [hH]
    rw [dif_neg (fun h => hΔy h.2)]

end Ext

end LeblSCV.Dev

-- ===== Weier =====

/-! Weierstrass-type setup: a holomorphic `G(z', t)` on a box with no zeros near `|t| = ρ`. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

lemma differentiableOn_finset_prod' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [DecidableEq ι] (u : Finset ι) {f : ι → E → ℂ} {s : Set E}
    (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  induction u using Finset.induction_on with
  | empty => simpa using differentiableOn_const 1
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Data of a Weierstrass-type box. -/
structure WSetup (d : ℕ) where
  O : Set ((Fin d → ℂ) × ℂ)
  hO : IsOpen O
  G : (Fin d → ℂ) × ℂ → ℂ
  hG : DifferentiableOn ℂ G O
  δ : ℝ
  ρ : ℝ
  hδ : 0 < δ
  hρ : 0 < ρ
  hbox : ∀ z' ∈ ball (0 : Fin d → ℂ) δ, ∀ t ∈ closedBall (0 : ℂ) ρ, (z', t) ∈ O
  hann : ∀ z' ∈ ball (0 : Fin d → ℂ) δ, ∀ t : ℂ, ρ / 2 ≤ ‖t‖ → ‖t‖ ≤ ρ → G (z', t) ≠ 0
  hcnt : ∀ z' ∈ ball (0 : Fin d → ℂ) δ,
    rootSum G 0 ρ (fun _ => 1) z' = rootSum G 0 ρ (fun _ => 1) 0

namespace WSetup

variable {d : ℕ} (W : WSetup d)

/-- The base `U'`. -/
def U' : Set (Fin d → ℂ) := ball 0 W.δ

lemma isOpen_U' : IsOpen W.U' := isOpen_ball

lemma sphere_ne {z' : Fin d → ℂ} (hz : z' ∈ W.U') : ∀ t ∈ sphere (0 : ℂ) W.ρ, W.G (z', t) ≠ 0 :=
  fun t ht => W.hann z' hz t (by rw [mem_sphere_zero_iff_norm] at ht; linarith [W.hρ])
    (by rw [mem_sphere_zero_iff_norm] at ht; linarith)

/-- The zero multiset over `z'`. -/
lemma spec {z' : Fin d → ℂ} (hz : z' ∈ W.U') :
    ∃ Z : Multiset ℂ, (∀ a, a ∈ Z ↔ a ∈ ball (0 : ℂ) W.ρ ∧ W.G (z', a) = 0) ∧
      (∀ (φ : ℂ → ℂ) (V : Set ℂ), IsOpen V → closedBall (0 : ℂ) W.ρ ⊆ V →
        DifferentiableOn ℂ φ V → rootSum W.G 0 W.ρ φ z' = (Z.map φ).sum) ∧
      (∀ a ∈ Z, (fderiv ℂ W.G (z', a) (0, 1) ≠ 0 ↔ Z.count a = 1)) :=
  rootSum_spec W.hO W.hG W.hρ (W.hbox z' hz) (W.sphere_ne hz)

/-- Zeros lie in the smaller disc. -/
lemma zero_mem_half {z' : Fin d → ℂ} (hz : z' ∈ W.U') {t : ℂ} (ht : t ∈ ball (0 : ℂ) W.ρ)
    (h0 : W.G (z', t) = 0) : ‖t‖ < W.ρ / 2 := by
  by_contra hc
  push Not at hc
  exact W.hann z' hz t hc (by simpa using (mem_ball_zero_iff.mp ht).le) h0

/-- Number of distinct zeros. -/
noncomputable def nd (z' : Fin d → ℂ) : ℕ := {t | t ∈ ball (0 : ℂ) W.ρ ∧ W.G (z', t) = 0}.ncard

/-- The total number of zeros (with multiplicity) at the centre. -/
noncomputable def m0 : ℕ :=
  Classical.choose (W.spec (mem_ball_self W.hδ : (0 : Fin d → ℂ) ∈ W.U')) |>.card

lemma nd_eq_card {z' : Fin d → ℂ} {Z : Multiset ℂ}
    (hZ : ∀ a, a ∈ Z ↔ a ∈ ball (0 : ℂ) W.ρ ∧ W.G (z', a) = 0) :
    W.nd z' = Z.toFinset.card := by
  classical
  rw [nd, ← Set.ncard_coe_finset]
  congr 1
  ext a; simp [hZ]

lemma card_eq_m0 {z' : Fin d → ℂ} (hz : z' ∈ W.U') {Z : Multiset ℂ}
    (hZ : ∀ a, a ∈ Z ↔ a ∈ ball (0 : ℂ) W.ρ ∧ W.G (z', a) = 0)
    (hsum : ∀ (φ : ℂ → ℂ) (V : Set ℂ), IsOpen V → closedBall (0 : ℂ) W.ρ ⊆ V →
        DifferentiableOn ℂ φ V → rootSum W.G 0 W.ρ φ z' = (Z.map φ).sum) :
    Multiset.card Z = W.m0 := by
  have h0 : (0 : Fin d → ℂ) ∈ W.U' := mem_ball_self W.hδ
  have hspec0 := Classical.choose_spec (W.spec h0)
  have e1 := hsum (fun _ => 1) univ isOpen_univ (subset_univ _) (differentiableOn_const 1)
  have e2 := hspec0.2.1 (fun _ => 1) univ isOpen_univ (subset_univ _) (differentiableOn_const 1)
  have := W.hcnt z' hz
  rw [e1, e2] at this
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

lemma nd_le_m0 {z' : Fin d → ℂ} (hz : z' ∈ W.U') : W.nd z' ≤ W.m0 := by
  obtain ⟨Z, hZ, hsum, -⟩ := W.spec hz
  rw [W.nd_eq_card hZ, ← W.card_eq_m0 hz hZ hsum]
  exact Multiset.toFinset_card_le Z

open Classical in
/-- The generic (= maximal) number of distinct zeros. -/
noncomputable def Dmax : ℕ := Nat.findGreatest (fun k => ∃ z' ∈ W.U', W.nd z' = k) W.m0

open Classical in
lemma exists_nd_eq_Dmax : ∃ z' ∈ W.U', W.nd z' = W.Dmax := by
  have h0 : (0 : Fin d → ℂ) ∈ W.U' := mem_ball_self W.hδ
  exact Nat.findGreatest_spec (P := fun k => ∃ z' ∈ W.U', W.nd z' = k) (W.nd_le_m0 h0) ⟨0, h0, rfl⟩

open Classical in
lemma nd_le_Dmax {z' : Fin d → ℂ} (hz : z' ∈ W.U') : W.nd z' ≤ W.Dmax := by
  exact Nat.le_findGreatest (P := fun k => ∃ z' ∈ W.U', W.nd z' = k) (W.nd_le_m0 hz) ⟨z', hz, rfl⟩

/-- The power sums. -/
noncomputable def psum (k : ℕ) : (Fin d → ℂ) → ℂ := rootSum W.G 0 W.ρ (fun t => t ^ k)

lemma differentiableOn_psum (k : ℕ) : DifferentiableOn ℂ (W.psum k) W.U' :=
  rootSum_differentiableOn W.hO W.hG W.hρ.le isOpen_univ (subset_univ _)
    (differentiableOn_pow k) (fun z hz t ht =>
      ⟨W.hbox z hz t (sphere_subset_closedBall ht), W.sphere_ne hz t ht⟩)

/-- The Hankel discriminant. -/
noncomputable def Δ (z' : Fin d → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin W.Dmax => W.psum ((i : ℕ) + j) z').det

lemma differentiableOn_Δ : DifferentiableOn ℂ W.Δ W.U' := by
  have : W.Δ = fun z' => ∑ σ : Equiv.Perm (Fin W.Dmax),
      (Equiv.Perm.sign σ : ℂ) * ∏ i, W.psum (((σ i : Fin W.Dmax) : ℕ) + i) z' := by
    funext z'
    rw [Δ, Matrix.det_apply]
    simp [Units.smul_def]
  rw [this]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  refine DifferentiableOn.const_mul ?_ _
  classical
  exact differentiableOn_finset_prod' Finset.univ
    (fun i _ => W.differentiableOn_psum (((σ i : Fin W.Dmax) : ℕ) + i))

lemma Δ_eq_hankel {z' : Fin d → ℂ} {Z : Multiset ℂ}
    (hsum : ∀ (φ : ℂ → ℂ) (V : Set ℂ), IsOpen V → closedBall (0 : ℂ) W.ρ ⊆ V →
        DifferentiableOn ℂ φ V → rootSum W.G 0 W.ρ φ z' = (Z.map φ).sum) :
    W.Δ z' = (hankel W.Dmax Z).det := by
  rw [Δ, hankel]
  congr 1
  ext i j
  simp only [Matrix.of_apply, psum]
  exact hsum _ univ isOpen_univ (subset_univ _) (differentiableOn_pow _)

lemma Δ_ne_zero_iff {z' : Fin d → ℂ} (hz : z' ∈ W.U') : W.Δ z' ≠ 0 ↔ W.nd z' = W.Dmax := by
  obtain ⟨Z, hZ, hsum, -⟩ := W.spec hz
  rw [W.Δ_eq_hankel hsum, Ne, det_hankel_eq_zero_iff _ _ (by
    rw [← W.nd_eq_card hZ]; exact W.nd_le_Dmax hz), ← W.nd_eq_card hZ]
  have := W.nd_le_Dmax hz
  omega

lemma Δ_not_eventually_zero {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ W.U') : ¬ ∀ᶠ z in 𝓝 z₀, W.Δ z = 0 := by
  intro hev
  obtain ⟨z₁, hz₁, hnd⟩ := W.exists_nd_eq_Dmax
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hU : ball z₀ r ∩ W.U' ⊆ W.U' := inter_subset_right
  have := eqOn_zero_ball_of_open W.differentiableOn_Δ (isOpen_ball.inter W.isOpen_U')
    ⟨z₀, mem_ball_self hr, hz₀⟩ hU (fun z hz => hrsub z hz.1) z₁ hz₁
  exact (W.Δ_ne_zero_iff hz₁).mpr hnd this

end WSetup

end LeblSCV.Dev

-- ===== Sheets =====

/-! Away from `{Δ = 0}` the zero set of `G` is a union of disjoint holomorphic sheets. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

lemma exists_sep (S : Finset ℂ) : ∃ η > 0, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → η ≤ dist a b := by
  classical
  by_cases hS : S.offDiag.Nonempty
  · obtain ⟨q, hq, hmin⟩ := S.offDiag.exists_min_image (fun q => dist q.1 q.2) hS
    rw [Finset.mem_offDiag] at hq
    refine ⟨dist q.1 q.2, dist_pos.mpr hq.2.2, fun a ha b hb hab => ?_⟩
    exact hmin (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
  · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
    exact absurd ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ hS

namespace WSetup

variable {d : ℕ} (W : WSetup d)

/-- **Local sheets.** Near a point `z₀` where the number of distinct zeros is maximal, the zeros of
`G(z, ·)` are given by finitely many holomorphic functions with values in disjoint discs. -/
lemma local_sheets {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ W.U') (hnd : W.nd z₀ = W.Dmax) :
    ∃ (S₀ : Finset ℂ) (η r : ℝ) (β : ℂ → (Fin d → ℂ) → ℂ), 0 < η ∧ 0 < r ∧ ball z₀ r ⊆ W.U' ∧
      (∀ b ∈ S₀, closedBall b η ⊆ ball (0 : ℂ) W.ρ) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → Disjoint (ball a η) (ball b η)) ∧
      (∀ b ∈ S₀, DifferentiableOn ℂ (β b) (ball z₀ r)) ∧
      (∀ z ∈ ball z₀ r, ∀ b ∈ S₀, β b z ∈ ball b η) ∧
      (∀ z ∈ ball z₀ r, ∀ t ∈ ball (0 : ℂ) W.ρ, W.G (z, t) = 0 ↔ ∃ b ∈ S₀, t = β b z) := by
  classical
  obtain ⟨Z₀, hZ₀, -, -⟩ := W.spec hz₀
  set S₀ := Z₀.toFinset with hS₀
  have hS₀mem : ∀ t, t ∈ S₀ ↔ t ∈ ball (0 : ℂ) W.ρ ∧ W.G (z₀, t) = 0 := by
    intro t; rw [hS₀, Multiset.mem_toFinset, hZ₀]
  have hcardS₀ : S₀.card = W.Dmax := by rw [← hnd, W.nd_eq_card hZ₀]
  obtain ⟨η₀, hη₀, hsep⟩ := exists_sep S₀
  set η : ℝ := min (η₀ / 3) (W.ρ / 4) with hηdef
  have hη : 0 < η := by have := W.hρ; positivity
  have hη3 : 3 * η ≤ η₀ := by rw [hηdef]; have := min_le_left (η₀ / 3) (W.ρ / 4); linarith
  have hηρ : η ≤ W.ρ / 4 := min_le_right _ _
  have hbhalf : ∀ b ∈ S₀, ‖b‖ < W.ρ / 2 := fun b hb =>
    W.zero_mem_half hz₀ ((hS₀mem b).mp hb).1 ((hS₀mem b).mp hb).2
  have hcb : ∀ b ∈ S₀, closedBall b η ⊆ ball (0 : ℂ) W.ρ := by
    intro b hb t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    calc ‖t‖ = ‖(t - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - b‖ + ‖b‖ := norm_add_le _ _
      _ < W.ρ := by linarith [hbhalf b hb]
  have hdisj : ∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → Disjoint (ball a η) (ball b η) := by
    intro a ha b hb hab
    rw [Set.disjoint_left]
    intro t hta htb
    have h1 := hsep a ha b hb hab
    have h2 : dist a b < 2 * η := by
      calc dist a b ≤ dist a t + dist t b := dist_triangle _ _ _
        _ < η + η := by
          refine add_lt_add ?_ (mem_ball.mp htb)
          rw [dist_comm]; exact mem_ball.mp hta
        _ = 2 * η := by ring
    linarith
  -- the only zero of `G(z₀, ·)` in `closedBall b η` is `b`
  have hiso : ∀ b ∈ S₀, ∀ t ∈ closedBall b η, W.G (z₀, t) = 0 → t = b := by
    intro b hb t ht h0
    have htS : t ∈ S₀ := (hS₀mem t).mpr ⟨hcb b hb ht, h0⟩
    by_contra hne
    have := hsep t htS b hb hne
    rw [mem_closedBall] at ht
    linarith
  -- local constancy of the counts in each disc
  have hslice : ∀ z ∈ W.U', ∀ b ∈ S₀, ∀ t ∈ closedBall b η, (z, t) ∈ W.O := fun z hz b hb t ht =>
    W.hbox z hz t (ball_subset_closedBall (hcb b hb ht))
  have hsph₀ : ∀ b ∈ S₀, ∀ t ∈ sphere b η, W.G (z₀, t) ≠ 0 := by
    intro b hb t ht h0
    have := hiso b hb t (sphere_subset_closedBall ht) h0
    subst this
    simp at ht; linarith
  have hcount : ∀ b ∈ S₀, ∀ᶠ z in 𝓝 z₀, (∀ t ∈ closedBall b η, (z, t) ∈ W.O) ∧
      (∀ t ∈ sphere b η, W.G (z, t) ≠ 0) ∧
      rootSum W.G b η (fun _ => 1) z = rootSum W.G b η (fun _ => 1) z₀ := fun b hb =>
    rootCount_eventually W.hO W.hG hη (hslice z₀ hz₀ b hb) (hsph₀ b hb)
  -- no zeros outside the small discs
  set K : Set ℂ := closedBall (0 : ℂ) W.ρ \ ⋃ b ∈ S₀, ball b η with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff
    (isOpen_biUnion fun b _ => isOpen_ball)
  set P : Set ((Fin d → ℂ) × ℂ) := {w | w ∈ W.O ∧ W.G w ≠ 0} with hP
  have hPo : IsOpen P := W.hG.continuousOn.isOpen_inter_preimage W.hO isOpen_ne
  have hK₀ : ∀ t ∈ K, (z₀, t) ∈ P := by
    intro t ht
    refine ⟨W.hbox z₀ hz₀ t ht.1, fun h0 => ?_⟩
    by_cases htρ : W.ρ / 2 ≤ ‖t‖
    · exact W.hann z₀ hz₀ t htρ (by simpa using ht.1) h0
    · push Not at htρ
      have htS : t ∈ S₀ := (hS₀mem t).mpr ⟨by rw [mem_ball_zero_iff]; linarith [W.hρ], h0⟩
      exact ht.2 (mem_biUnion htS (mem_ball_self hη))
  have hKev := eventually_slice_mem hPo hKc hK₀
  have hall : ∀ᶠ z in 𝓝 z₀, z ∈ W.U' ∧ (∀ t ∈ K, (z, t) ∈ P) ∧ ∀ b ∈ S₀,
      ((∀ t ∈ closedBall b η, (z, t) ∈ W.O) ∧ (∀ t ∈ sphere b η, W.G (z, t) ≠ 0) ∧
        rootSum W.G b η (fun _ => 1) z = rootSum W.G b η (fun _ => 1) z₀) :=
    Filter.Eventually.and (W.isOpen_U'.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ W.U')
      (hKev.and ((Filter.eventually_all_finset S₀).mpr hcount))
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.mp hall
  -- counts at `z₀` are positive
  have hpos : ∀ b ∈ S₀, ∃ Zb : Multiset ℂ, (∀ a, a ∈ Zb ↔ a ∈ ball b η ∧ W.G (z₀, a) = 0) ∧
      rootSum W.G b η (fun _ => 1) z₀ = Multiset.card Zb ∧ b ∈ Zb := by
    intro b hb
    obtain ⟨Zb, hZb, -, hc, -⟩ := rootSum_one_eq_card W.hO W.hG hη (hslice z₀ hz₀ b hb)
      (hsph₀ b hb)
    exact ⟨Zb, hZb, hc, (hZb b).mpr ⟨mem_ball_self hη, ((hS₀mem b).mp hb).2⟩⟩
  set μ : ℂ → ℂ := fun b => rootSum W.G b η (fun _ => 1) z₀ with hμ
  set β : ℂ → (Fin d → ℂ) → ℂ := fun b z => rootSum W.G b η id z / μ b with hβ
  -- the zero structure for `z` near `z₀`
  have hstruct : ∀ z ∈ ball z₀ r, ∀ b ∈ S₀,
      (∀ t ∈ ball b η, W.G (z, t) = 0 → t = β b z) ∧ β b z ∈ ball b η ∧ W.G (z, β b z) = 0 := by
    intro z hz
    obtain ⟨hzU, hzK, hzb⟩ := hrsub z hz
    -- each disc contains a zero
    have hex : ∀ b ∈ S₀, ∃ t ∈ ball b η, W.G (z, t) = 0 := by
      intro b hb
      obtain ⟨hs1, hs2, hs3⟩ := hzb b hb
      obtain ⟨Zb, hZb, -, hc, -⟩ := rootSum_one_eq_card W.hO W.hG hη hs1 hs2
      obtain ⟨Zb₀, -, hc₀, hb₀⟩ := hpos b hb
      rw [hs3, hc₀] at hc
      have hc' : Multiset.card Zb = Multiset.card Zb₀ := by exact_mod_cast hc.symm
      have h1 : 0 < Multiset.card Zb₀ := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb₀⟩
      obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (hc' ▸ h1)
      exact ⟨t, ((hZb t).mp ht).1, ((hZb t).mp ht).2⟩
    -- every zero lies in one of the discs
    have hin : ∀ t ∈ ball (0 : ℂ) W.ρ, W.G (z, t) = 0 → ∃ b ∈ S₀, t ∈ ball b η := by
      intro t ht h0
      by_contra hno
      push Not at hno
      have htK : t ∈ K := ⟨ball_subset_closedBall ht, by
        simp only [mem_iUnion, not_exists]; exact fun b hb => hno b hb⟩
      exact (hzK t htK).2 h0
    -- counting
    obtain ⟨Z, hZ, -, -⟩ := W.spec hzU
    set Tf := Z.toFinset with hTf
    have hTfmem : ∀ t, t ∈ Tf ↔ t ∈ ball (0 : ℂ) W.ρ ∧ W.G (z, t) = 0 := by
      intro t; rw [hTf, Multiset.mem_toFinset, hZ]
    set Tb : ℂ → Finset ℂ := fun b => Tf.filter (· ∈ ball b η) with hTb
    have hunion : Tf = S₀.biUnion Tb := by
      ext t
      simp only [Finset.mem_biUnion, hTb, Finset.mem_filter]
      constructor
      · intro ht
        obtain ⟨b, hb, htb⟩ := hin t ((hTfmem t).mp ht).1 ((hTfmem t).mp ht).2
        exact ⟨b, hb, ht, htb⟩
      · rintro ⟨b, -, ht, -⟩; exact ht
    have hpd : (S₀ : Set ℂ).PairwiseDisjoint Tb := by
      intro a ha b hb hab
      simp only [Function.onFun, hTb]
      rw [Finset.disjoint_left]
      intro t hta htb
      simp only [Finset.mem_filter] at hta htb
      exact Set.disjoint_left.mp (hdisj a ha b hb hab) hta.2 htb.2
    have hcardT : Tf.card = ∑ b ∈ S₀, (Tb b).card := by rw [hunion, Finset.card_biUnion hpd]
    have hge : ∀ b ∈ S₀, 1 ≤ (Tb b).card := by
      intro b hb
      obtain ⟨t, htb, h0⟩ := hex b hb
      refine Finset.card_pos.mpr ⟨t, ?_⟩
      simp only [hTb, Finset.mem_filter]
      exact ⟨(hTfmem t).mpr ⟨hcb b hb (ball_subset_closedBall htb), h0⟩, htb⟩
    have hle : Tf.card ≤ S₀.card := by
      rw [hcardS₀, ← W.nd_eq_card hZ]; exact W.nd_le_Dmax hzU
    have hone : ∀ b ∈ S₀, (Tb b).card = 1 := by
      have hsplit : ∑ b ∈ S₀, (Tb b).card = ∑ b ∈ S₀, 1 + ∑ b ∈ S₀, ((Tb b).card - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b hb => by have := hge b hb; omega
      have h0 : ∑ b ∈ S₀, ((Tb b).card - 1) = 0 := by
        have : ∑ b ∈ S₀, (1 : ℕ) = S₀.card := by simp
        omega
      intro b hb
      have := (Finset.sum_eq_zero_iff.mp h0) b hb
      have := hge b hb
      omega
    intro b hb
    obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp (hone b hb)
    have hτmem : τ ∈ Tb b := by rw [hτ]; exact Finset.mem_singleton_self τ
    simp only [hTb, Finset.mem_filter] at hτmem
    have huniq : ∀ t ∈ ball b η, W.G (z, t) = 0 → t = τ := by
      intro t ht h0
      have : t ∈ Tb b := by
        simp only [hTb, Finset.mem_filter]
        exact ⟨(hTfmem t).mpr ⟨hcb b hb (ball_subset_closedBall ht), h0⟩, ht⟩
      rw [hτ] at this; exact Finset.mem_singleton.mp this
    -- the integral formula gives `β b z = τ`
    obtain ⟨hs1, hs2, hs3⟩ := hzb b hb
    obtain ⟨Zb, hZb, -, hc, hsum⟩ := rootSum_one_eq_card W.hO W.hG hη hs1 hs2
    have hall : ∀ a ∈ Zb, a = τ := fun a ha => huniq a ((hZb a).mp ha).1 ((hZb a).mp ha).2
    have hZbrep : Zb = Multiset.replicate (Multiset.card Zb) τ := Multiset.eq_replicate_card.mpr hall
    obtain ⟨Zb₀, -, hc₀, hb₀⟩ := hpos b hb
    have hμ0 : μ b ≠ 0 := by
      simp only [hμ]; rw [hc₀]
      exact_mod_cast (Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb₀⟩).ne'
    have hβτ : β b z = τ := by
      simp only [hβ]
      rw [hsum, hZbrep, Multiset.sum_replicate, nsmul_eq_mul]
      have : (Multiset.card Zb : ℂ) = μ b := by rw [← hc, hs3]
      rw [this]; field_simp
    rw [hβτ]
    exact ⟨huniq, hτmem.2, ((hTfmem τ).mp hτmem.1).2⟩
  refine ⟨S₀, η, r, β, hη, hr, fun z hz => (hrsub z hz).1, hcb, hdisj, ?_, ?_, ?_⟩
  · intro b hb
    have := rootSum_differentiableOn (φ := id) (c := b) (R := η) W.hO W.hG hη.le isOpen_univ
      (subset_univ _) differentiableOn_id (V := ball z₀ r) (fun z hz t ht =>
        ⟨((hrsub z hz).2.2 b hb).1 t (sphere_subset_closedBall ht),
          ((hrsub z hz).2.2 b hb).2.1 t ht⟩)
    have h2 := this.mul_const ((μ b)⁻¹)
    refine h2.congr fun z _ => ?_
    simp [hβ, div_eq_mul_inv]
  · intro z hz b hb; exact (hstruct z hz b hb).2.1
  · intro z hz t ht
    constructor
    · intro h0
      obtain ⟨hzU, hzK, -⟩ := hrsub z hz
      by_contra hno
      push Not at hno
      have htK : t ∈ K := ⟨ball_subset_closedBall ht, by
        simp only [mem_iUnion, not_exists]
        intro b hb htb
        exact hno b hb ((hstruct z hz b hb).1 t htb h0)⟩
      exact (hzK t htK).2 h0
    · rintro ⟨b, hb, rfl⟩; exact (hstruct z hz b hb).2.2

end WSetup

end LeblSCV.Dev

-- ===== Select =====

/-! The analytic set `Y` inside the zero set of `G`; selection of whole sheets. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

lemma preconnected_prop_const {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {P : α → Prop}
    (hloc : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → (P y ↔ P x)) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    P x ↔ P y := by
  classical
  have hc : ContinuousOn (fun z => decide (P z)) s := by
    intro z hz
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc z hz), self_mem_nhdsWithin] with w hw hws
    simp [hw hws]
  have := hs.constant hc hx hy
  simpa using this

/-- An analytic hypersurface `Y` inside the zero set of a Weierstrass-type `G`. -/
structure YSetup (d : ℕ) extends WSetup d where
  Y : Set ((Fin d → ℂ) × ℂ)
  hYG : ∀ y ∈ Y, y ∈ O → G y = 0
  hYclosed : ∀ y ∈ O, (∀ V ∈ 𝓝 y, (V ∩ Y).Nonempty) → y ∈ Y
  hLE : ∀ x ∈ Y, x ∈ O → ∀ N : Set ((Fin d → ℂ) × ℂ), IsOpen N → x ∈ N →
    ∀ h : (Fin d → ℂ) × ℂ → ℂ, DifferentiableOn ℂ h N → (∀ z ∈ Y ∩ N, h z = 0) →
      fderiv ℂ h x ≠ 0 → ∃ N' : Set ((Fin d → ℂ) × ℂ), IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧
        ∀ z ∈ N', z ∈ Y ↔ h z = 0
  hdense : ∀ x ∈ Y, x ∈ O → ∀ V ∈ 𝓝 x, ∃ x' ∈ Y ∩ V, ∃ N : Set ((Fin d → ℂ) × ℂ), IsOpen N ∧
    x' ∈ N ∧ ∃ h : (Fin d → ℂ) × ℂ → ℂ, DifferentiableOn ℂ h N ∧ fderiv ℂ h x' ≠ 0 ∧
      ∀ z ∈ N, z ∈ Y ↔ h z = 0

namespace YSetup

variable {d : ℕ} (W : YSetup d)

/-- **Selection of sheets**: each local sheet lies entirely in `Y` or is disjoint from it. -/
lemma sheet_all_or_none {z₀ : Fin d → ℂ} {S₀ : Finset ℂ} {η r : ℝ} {β : ℂ → (Fin d → ℂ) → ℂ}
    (hη : 0 < η) (hr : 0 < r) (hrU : ball z₀ r ⊆ W.U')
    (hcb : ∀ b ∈ S₀, closedBall b η ⊆ ball (0 : ℂ) W.ρ)
    (hdisj : ∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → Disjoint (ball a η) (ball b η))
    (hβd : ∀ b ∈ S₀, DifferentiableOn ℂ (β b) (ball z₀ r))
    (hβm : ∀ z ∈ ball z₀ r, ∀ b ∈ S₀, β b z ∈ ball b η)
    (hiff : ∀ z ∈ ball z₀ r, ∀ t ∈ ball (0 : ℂ) W.ρ, W.G (z, t) = 0 ↔ ∃ b ∈ S₀, t = β b z)
    {b : ℂ} (hb : b ∈ S₀) {z₁ z₂ : Fin d → ℂ} (hz₁ : z₁ ∈ ball z₀ r) (hz₂ : z₂ ∈ ball z₀ r) :
    (z₁, β b z₁) ∈ W.Y ↔ (z₂, β b z₂) ∈ W.Y := by
  have hO : ∀ z ∈ ball z₀ r, ∀ t ∈ closedBall b η, (z, t) ∈ W.O := fun z hz t ht =>
    W.hbox z (hrU hz) t (ball_subset_closedBall (hcb b hb ht))
  have hcont : ∀ z ∈ ball z₀ r, ContinuousAt (fun z => (z, β b z)) z := fun z hz =>
    continuousAt_id.prodMk ((hβd b hb z hz).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  refine preconnected_prop_const (convex_ball z₀ r).isPreconnected (P := fun z => (z, β b z) ∈ W.Y)
    (fun x hx => ?_) hz₁ hz₂
  by_cases hxY : (x, β b x) ∈ W.Y
  · -- openness via the hypersurface lemma
    set N : Set ((Fin d → ℂ) × ℂ) := ball z₀ r ×ˢ ball b η with hN
    have hNo : IsOpen N := isOpen_ball.prod isOpen_ball
    set h : (Fin d → ℂ) × ℂ → ℂ := fun w => w.2 - β b w.1 with hh
    have hhd : DifferentiableOn ℂ h N := by
      intro w hw
      refine DifferentiableWithinAt.sub differentiableWithinAt_snd ?_
      exact ((hβd b hb w.1 hw.1).differentiableAt (isOpen_ball.mem_nhds hw.1)).comp w
        differentiableAt_fst |>.differentiableWithinAt
    have hxN : (x, β b x) ∈ N := ⟨hx, hβm x hx b hb⟩
    have hYN : ∀ w ∈ W.Y ∩ N, h w = 0 := by
      rintro ⟨z, t⟩ ⟨hwY, hz, ht⟩
      have hG0 := W.hYG _ hwY (hO z hz t (ball_subset_closedBall ht))
      obtain ⟨b', hb', rfl⟩ := (hiff z hz t (hcb b hb (ball_subset_closedBall ht))).mp hG0
      have hbb : b' = b := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj b' hb' b hb hne) (hβm z hz b' hb') ht
      subst hbb
      simp [hh]
    have hdh : fderiv ℂ h (x, β b x) ≠ 0 := by
      have hd : HasFDerivAt h (ContinuousLinearMap.snd ℂ (Fin d → ℂ) ℂ -
          (fderiv ℂ (β b) x).comp (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ)) (x, β b x) := by
        refine (hasFDerivAt_snd).sub ?_
        exact ((hβd b hb x hx).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt.comp
          (x, β b x) hasFDerivAt_fst
      rw [hd.fderiv]
      intro h0
      have := congrArg (fun L => L ((0 : Fin d → ℂ), (1 : ℂ))) h0
      simp at this
    obtain ⟨N', hN'o, hxN', hN'N, hN'iff⟩ :=
      W.hLE _ hxY (hO x hx _ (ball_subset_closedBall (hβm x hx b hb))) N hNo hxN h hhd hYN hdh
    have hev : ∀ᶠ z in 𝓝 x, (z, β b z) ∈ N' := (hcont x hx).preimage_mem_nhds (hN'o.mem_nhds hxN')
    filter_upwards [hev] with z hz _
    exact ⟨fun _ => hxY, fun _ => (hN'iff _ hz).mpr (by simp [hh])⟩
  · -- closedness
    have : ∀ᶠ z in 𝓝 x, (z, β b z) ∉ W.Y := by
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      apply hxY
      refine W.hYclosed _ (hO x hx _ (ball_subset_closedBall (hβm x hx b hb))) fun V hV => ?_
      have hV' : (fun z => (z, β b z)) ⁻¹' V ∈ 𝓝 x := (hcont x hx).preimage_mem_nhds hV
      obtain ⟨z, hzY, hzV⟩ := (hcon.and_eventually hV').exists
      exact ⟨_, hzV, by simpa using hzY⟩
    filter_upwards [this] with z hz _
    exact ⟨fun h => absurd h hz, fun h => absurd h hxY⟩

end YSetup

end LeblSCV.Dev

-- ===== Fhat =====

/-! The defining function `F̂`: the product of `(t - b)` over the points `b` of `Y` above `z`,
extended across `{Δ = 0}` by the Riemann extension theorem. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

namespace YSetup

variable {d : ℕ} (W : YSetup d)

/-- Points of `Y` above `z`. -/
def XR (z : Fin d → ℂ) : Set ℂ := {t | t ∈ ball (0 : ℂ) W.ρ ∧ (z, t) ∈ W.Y}

lemma XR_finite {z : Fin d → ℂ} (hz : z ∈ W.U') : (W.XR z).Finite := by
  obtain ⟨Z, hZ, -, -⟩ := W.spec hz
  refine Z.toFinset.finite_toSet.subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, hZ]
  exact ⟨ht.1, W.hYG _ ht.2 (W.hbox z hz t (ball_subset_closedBall ht.1))⟩

lemma XR_ncard_le {z : Fin d → ℂ} (hz : z ∈ W.U') : (W.XR z).ncard ≤ W.m0 := by
  refine le_trans ?_ (W.nd_le_m0 hz)
  obtain ⟨Z, hZ, -, -⟩ := W.spec hz
  have hfin : {t | t ∈ ball (0 : ℂ) W.ρ ∧ W.G (z, t) = 0}.Finite := by
    refine Z.toFinset.finite_toSet.subset fun t ht => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, hZ]; exact ht
  exact Set.ncard_le_ncard (fun t ht => ⟨ht.1, W.hYG _ ht.2
    (W.hbox z hz t (ball_subset_closedBall ht.1))⟩) hfin

open Classical in
/-- The product over `Y`-points. -/
noncomputable def F0 (y : (Fin d → ℂ) × ℂ) : ℂ :=
  if h : (W.XR y.1).Finite then ∏ b ∈ h.toFinset, (y.2 - b) else 0

/-- The box `Q`. -/
def Q : Set ((Fin d → ℂ) × ℂ) := W.U' ×ˢ ball (0 : ℂ) W.ρ

lemma isOpen_Q : IsOpen W.Q := W.isOpen_U'.prod isOpen_ball

lemma Q_sub_O : W.Q ⊆ W.O := fun y hy => W.hbox y.1 hy.1 y.2 (ball_subset_closedBall hy.2)

/-- Local product form of `F0` where `Δ ≠ 0`. -/
lemma F0_local {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ W.U') (hΔ : W.Δ z₀ ≠ 0) :
    ∃ (r : ℝ) (I : Finset ℂ) (β : ℂ → (Fin d → ℂ) → ℂ), 0 < r ∧ ball z₀ r ⊆ W.U' ∧
      (∀ b ∈ I, DifferentiableOn ℂ (β b) (ball z₀ r)) ∧
      (∀ z ∈ ball z₀ r, Set.InjOn (fun b => β b z) I) ∧
      (∀ z ∈ ball z₀ r, W.XR z = (fun b => β b z) '' I) ∧
      (∀ z ∈ ball z₀ r, ∀ t, W.F0 (z, t) = ∏ b ∈ I, (t - β b z)) := by
  classical
  obtain ⟨S₀, η, r, β, hη, hr, hrU, hcb, hdisj, hβd, hβm, hiff⟩ :=
    W.local_sheets hz₀ ((W.Δ_ne_zero_iff hz₀).mp hΔ)
  set I := S₀.filter (fun b => (z₀, β b z₀) ∈ W.Y) with hI
  have hsel : ∀ z ∈ ball z₀ r, ∀ b ∈ S₀, ((z, β b z) ∈ W.Y ↔ (z₀, β b z₀) ∈ W.Y) := by
    intro z hz b hb
    exact W.sheet_all_or_none hη hr hrU hcb hdisj hβd hβm hiff hb hz (mem_ball_self hr)
  have hinj : ∀ z ∈ ball z₀ r, Set.InjOn (fun b => β b z) S₀ := by
    intro z hz a ha b hb hab
    by_contra hne
    have hab' : β a z = β b z := hab
    exact Set.disjoint_left.mp (hdisj a ha b hb hne) (hβm z hz a ha) (hab' ▸ hβm z hz b hb)
  have hXR : ∀ z ∈ ball z₀ r, W.XR z = (fun b => β b z) '' I := by
    intro z hz
    ext t
    simp only [XR, mem_setOf_eq, mem_image, hI, Finset.coe_filter]
    constructor
    · rintro ⟨ht, htY⟩
      have hG0 := W.hYG _ htY (W.hbox z (hrU hz) t (ball_subset_closedBall ht))
      obtain ⟨b, hb, rfl⟩ := (hiff z hz t ht).mp hG0
      exact ⟨b, ⟨hb, (hsel z hz b hb).mp htY⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hbY⟩, rfl⟩
      exact ⟨hcb b hb (ball_subset_closedBall (hβm z hz b hb)), (hsel z hz b hb).mpr hbY⟩
  refine ⟨r, I, β, hr, hrU, fun b hb => hβd b (Finset.mem_filter.mp hb).1,
    fun z hz => (hinj z hz).mono (fun b hb => (Finset.mem_filter.mp hb).1), hXR, ?_⟩
  intro z hz t
  have hfin := W.XR_finite (hrU hz)
  simp only [F0, dif_pos hfin]
  have hfs : hfin.toFinset = I.image (fun b => β b z) := by
    ext s
    rw [Set.Finite.mem_toFinset, hXR z hz, Finset.mem_image]
    simp
  rw [hfs, Finset.prod_image (fun a ha b hb hab =>
    (hinj z hz) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)]

lemma F0_bound {y : (Fin d → ℂ) × ℂ} (hy : y ∈ W.Q) : ‖W.F0 y‖ ≤ (2 * W.ρ + 1) ^ W.m0 := by
  classical
  have hfin := W.XR_finite hy.1
  simp only [F0, dif_pos hfin]
  rw [norm_prod]
  have h1 : ∀ b ∈ hfin.toFinset, ‖y.2 - b‖ ≤ 2 * W.ρ + 1 := by
    intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    have := norm_sub_le y.2 b
    have h2 : ‖y.2‖ < W.ρ := by simpa using hy.2
    have h3 : ‖b‖ < W.ρ := by simpa using hb.1
    linarith
  calc ∏ b ∈ hfin.toFinset, ‖y.2 - b‖ ≤ ∏ _b ∈ hfin.toFinset, (2 * W.ρ + 1) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) h1
    _ = (2 * W.ρ + 1) ^ hfin.toFinset.card := Finset.prod_const _
    _ ≤ (2 * W.ρ + 1) ^ W.m0 := by
        refine pow_le_pow_right₀ (by linarith [W.hρ]) ?_
        rw [← Set.ncard_eq_toFinset_card _ hfin]
        exact W.XR_ncard_le hy.1

lemma Δ_fst_not_eventually_zero {y : (Fin d → ℂ) × ℂ} (hy : y ∈ W.Q) :
    ¬ ∀ᶠ w in 𝓝 y, W.Δ w.1 = 0 := by
  obtain ⟨y1, y2⟩ := y
  intro hev
  apply W.Δ_not_eventually_zero hy.1
  have hc : Continuous (fun z : Fin d → ℂ => (z, y2)) := by fun_prop
  have := (hc.tendsto y1).eventually hev
  exact this

lemma exists_Fhat : ∃ F : (Fin d → ℂ) × ℂ → ℂ, DifferentiableOn ℂ F W.Q ∧
    ∀ y ∈ W.Q, W.Δ y.1 ≠ 0 → F y = W.F0 y := by
  refine riemann_extension' W.isOpen_Q (Δ := fun y => W.Δ y.1) (F := W.F0) ?_
    (fun y hy => W.Δ_fst_not_eventually_zero hy) ?_ ?_
  · exact fun y hy => (W.differentiableOn_Δ y.1 hy.1).comp y differentiableWithinAt_fst
      (fun w hw => hw.1)
  · intro y hy
    obtain ⟨r, I, β, hr, hrU, hβd, -, -, hF0⟩ := W.F0_local hy.1.1 hy.2
    have hloc : W.F0 =ᶠ[𝓝 y] fun w => ∏ b ∈ I, (w.2 - β b w.1) := by
      have : ball y.1 r ×ˢ (univ : Set ℂ) ∈ 𝓝 y :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hr, mem_univ _⟩
      filter_upwards [this] with w hw
      exact hF0 w.1 hw.1 w.2
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hloc).differentiableWithinAt
    classical
    have : DifferentiableOn ℂ (fun w : (Fin d → ℂ) × ℂ => ∏ b ∈ I, (w.2 - β b w.1))
        (ball y.1 r ×ˢ univ) := by
      refine differentiableOn_finset_prod' I fun b hb => ?_
      intro w hw
      exact differentiableWithinAt_snd.sub (((hβd b hb) w.1 hw.1).differentiableAt
        (isOpen_ball.mem_nhds hw.1) |>.comp w differentiableAt_fst |>.differentiableWithinAt)
    exact (this y ⟨mem_ball_self hr, mem_univ _⟩).differentiableAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hr, mem_univ _⟩)
  · intro y hy
    exact ⟨W.Q, W.isOpen_Q.mem_nhds hy, (2 * W.ρ + 1) ^ W.m0, fun z hz _ _ => W.F0_bound hz⟩

/-- The extended defining function. -/
noncomputable def Fhat : (Fin d → ℂ) × ℂ → ℂ := Classical.choose W.exists_Fhat

lemma Fhat_diff : DifferentiableOn ℂ W.Fhat W.Q := (Classical.choose_spec W.exists_Fhat).1

lemma Fhat_eq {y : (Fin d → ℂ) × ℂ} (hy : y ∈ W.Q) (hΔ : W.Δ y.1 ≠ 0) : W.Fhat y = W.F0 y :=
  (Classical.choose_spec W.exists_Fhat).2 y hy hΔ

end YSetup

end LeblSCV.Dev

-- ===== Vert =====

/-! Vertical segments: if a smooth hypersurface has the last coordinate direction tangent at all
of its points near `y`, it contains the vertical segment through `y`. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

lemma insertNth_add_single_succAbove {d : ℕ} (j : Fin (d + 1)) (a : ℂ) (w : Fin d → ℂ)
    (t' : Fin d) (s : ℂ) :
    Fin.insertNth (α := fun _ => ℂ) j a (w + s • Pi.single t' 1) =
      Fin.insertNth (α := fun _ => ℂ) j a w + s • Pi.single (j.succAbove t') 1 := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp [Pi.single_apply, (Fin.succAbove_ne _ t').symm]
  · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    by_cases hk : k = t'
    · subst hk; simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne]
      exact fun h => hk (Fin.succAbove_right_injective h)

/-- **Vertical segment lemma.** -/
lemma eventually_vertical_zero {d : ℕ} {N : Set (Fin (d + 1) → ℂ)} (hN : IsOpen N)
    {h : (Fin (d + 1) → ℂ) → ℂ} (hh : DifferentiableOn ℂ h N) {y : Fin (d + 1) → ℂ}
    (hyN : y ∈ N) (hy : h y = 0) (hd : fderiv ℂ h y ≠ 0)
    (hvert : ∀ z ∈ N, h z = 0 → fderiv ℂ h z (Pi.single (Fin.last d) 1) = 0) :
    ∀ᶠ s in 𝓝 (0 : ℂ), h (y + s • Pi.single (Fin.last d) 1) = 0 := by
  obtain ⟨j, hj⟩ := exists_coord_fderiv_ne hd
  have hjl : j ≠ Fin.last d := by
    rintro rfl; exact hj (hvert y hyN hy)
  obtain ⟨t', ht'⟩ := Fin.exists_succAbove_eq hjl.symm
  have hdh : DifferentiableOn ℂ (fderiv ℂ h) N :=
    (contDiffOn_nat_of_differentiableOn hN 2 hh).fderiv_of_isOpen hN (m := 1) (by norm_num)
      |>.differentiableOn (by norm_num)
  set N₁ : Set (Fin (d + 1) → ℂ) := {z | z ∈ N ∧ fderiv ℂ h z (Pi.single j 1) ≠ 0} with hN₁
  have hN₁o : IsOpen N₁ := by
    have hc : ContinuousOn (fun z => fderiv ℂ h z (Pi.single j 1)) N :=
      (hdh.continuousOn).clm_apply continuousOn_const
    exact hc.isOpen_inter_preimage hN isOpen_ne
  obtain ⟨δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ :=
    exists_graph_of_partial_ne hN₁o ⟨hyN, hj⟩ (hh.mono fun z hz => hz.1) hy j hj
  set Φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w => Fin.insertNth j (φ w) w with hΦ
  have hlin : Differentiable ℂ (fun p : (Fin d → ℂ) × ℂ =>
      (Fin.insertNth j p.2 p.1 : Fin (d + 1) → ℂ)) := (split j).symm.differentiable
  have hΦN₁ : ∀ w ∈ ball (Fin.removeNth j y) δ, Φ w ∈ N₁ := fun w hw =>
    hbox w hw _ (ball_subset_closedBall (hφb w hw))
  have hΦzero : ∀ w ∈ ball (Fin.removeNth j y) δ, h (Φ w) = 0 := fun w hw =>
    (hiff w hw _ (hφb w hw)).mpr rfl
  -- the partial derivative of `φ` along `t'` vanishes
  have hφ' : ∀ w ∈ ball (Fin.removeNth j y) δ, fderiv ℂ φ w (Pi.single t' 1) = 0 := by
    intro w hw
    have hφw : DifferentiableAt ℂ φ w := (hφd w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    have hΦd : HasFDerivAt Φ ((split j).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℂ _).prod (fderiv ℂ φ w))) w := by
      have := (split j).symm.hasFDerivAt.comp w
        ((hasFDerivAt_id w).prodMk hφw.hasFDerivAt)
      exact this
    have hhΦ : HasFDerivAt h (fderiv ℂ h (Φ w)) (Φ w) :=
      ((hh _ (hΦN₁ w hw).1).differentiableAt (hN.mem_nhds (hΦN₁ w hw).1)).hasFDerivAt
    have hcomp := hhΦ.comp w hΦd
    have hzero : fderiv ℂ (h ∘ Φ) w = 0 := by
      have : (h ∘ Φ) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu using hΦzero u hu
      rw [this.fderiv_eq]; simp
    rw [hcomp.fderiv] at hzero
    have h1 := congrArg (fun L => L (Pi.single t' 1)) hzero
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id] at h1
    -- `(split j).symm (e_{t'}, c) = c • e_j + e_last`
    have hsplit : (split j).symm.toContinuousLinearMap (Pi.single t' 1, fderiv ℂ φ w (Pi.single t' 1)) =
        fderiv ℂ φ w (Pi.single t' 1) • Pi.single j 1 + Pi.single (Fin.last d) 1 := by
      simp only [ContinuousLinearEquiv.coe_coe, split_symm_apply]
      have := insertNth_add_single_succAbove j (fderiv ℂ φ w (Pi.single t' 1)) 0 t' 1
      rw [zero_add, one_smul, ht'] at this
      rw [this]
      ext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · simp
      · simp [Pi.single_apply, Fin.succAbove_ne]
    rw [hsplit, map_add, map_smul, hvert _ (hΦN₁ w hw).1 (hΦzero w hw), add_zero,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hΦN₁ w hw).2
  -- hence `φ` is constant along `t'`
  have hyj : y j = φ (Fin.removeNth j y) := by
    have := hiff (Fin.removeNth j y) (mem_ball_self hδ) (y j) (mem_ball_self hε)
    rw [show Fin.insertNth j (y j) (Fin.removeNth j y) = y by simp [Fin.insertNth_eq_iff]] at this
    exact this.mp hy
  have hT : ∀ s : ℂ, s ∈ ball (0 : ℂ) δ →
      Fin.removeNth j y + s • Pi.single t' 1 ∈ ball (Fin.removeNth j y) δ := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have : ‖(Pi.single t' (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; by_cases hi : i = t' <;> simp [Pi.single_apply, hi]
    calc ‖s‖ * ‖(Pi.single t' (1 : ℂ) : Fin d → ℂ)‖ ≤ ‖s‖ * 1 := by gcongr
      _ < δ := by simpa using hs
  have hconst : ∀ s ∈ ball (0 : ℂ) δ, φ (Fin.removeNth j y + s • Pi.single t' 1) = y j := by
    have hk : DifferentiableOn ℂ (fun s : ℂ => φ (Fin.removeNth j y + s • Pi.single t' 1))
        (ball (0 : ℂ) δ) := by
      intro s hs
      exact ((hφd _ (hT s hs)).differentiableAt (isOpen_ball.mem_nhds (hT s hs))).comp s
        (by fun_prop) |>.differentiableWithinAt
    have hk' : EqOn (deriv fun s : ℂ => φ (Fin.removeNth j y + s • Pi.single t' 1)) 0
        (ball (0 : ℂ) δ) := by
      intro s hs
      have h1 := hasDerivAt_line isOpen_ball hφd (hT s hs)
      rw [h1.deriv]
      exact hφ' _ (hT s hs)
    intro s hs
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected hk hk'
      hs (mem_ball_self hδ)
    simpa [← hyj] using this
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with s hs
  have heq : y + s • Pi.single (Fin.last d) 1 =
      Fin.insertNth (α := fun _ => ℂ) j (φ (Fin.removeNth j y + s • Pi.single t' 1))
        (Fin.removeNth j y + s • Pi.single t' 1) := by
    rw [hconst s hs, insertNth_add_single_succAbove, ht']
    congr 1
    simp [Fin.insertNth_eq_iff]
  rw [heq]
  exact hΦzero _ (hT s hs)

/-- Vertical segment lemma in product coordinates `(z', t) ∈ ℂ^d × ℂ`. -/
lemma eventually_vertical_zero_prod {d : ℕ} {N : Set ((Fin d → ℂ) × ℂ)} (hN : IsOpen N)
    {h : (Fin d → ℂ) × ℂ → ℂ} (hh : DifferentiableOn ℂ h N) {y : (Fin d → ℂ) × ℂ}
    (hyN : y ∈ N) (hy : h y = 0) (hd : fderiv ℂ h y ≠ 0)
    (hvert : ∀ z ∈ N, h z = 0 → fderiv ℂ h z (0, 1) = 0) :
    ∀ᶠ s in 𝓝 (0 : ℂ), h (y.1, y.2 + s) = 0 := by
  set S := split (d := d) (Fin.last d) with hS
  set N' := S ⁻¹' N with hN'
  have hN'o : IsOpen N' := hN.preimage S.continuous
  set h' := h ∘ S with hh'
  have hh'd : DifferentiableOn ℂ h' N' := fun z hz =>
    ((hh _ hz).differentiableAt (hN.mem_nhds hz)).comp z S.differentiableAt
      |>.differentiableWithinAt
  have hfd : ∀ z ∈ N', fderiv ℂ h' z = (fderiv ℂ h (S z)).comp S.toContinuousLinearMap := by
    intro z hz
    exact (((hh _ hz).differentiableAt (hN.mem_nhds hz)).hasFDerivAt.comp z
      S.hasFDerivAt).fderiv
  have hSe : S (Pi.single (Fin.last d) 1) = ((0 : Fin d → ℂ), (1 : ℂ)) := by
    rw [← split_symm_zero_one (Fin.last d), ContinuousLinearEquiv.apply_symm_apply]
  have hyN' : S.symm y ∈ N' := by simpa [hN'] using hyN
  have hd' : fderiv ℂ h' (S.symm y) ≠ 0 := by
    rw [hfd _ hyN']
    intro h0
    apply hd
    refine ContinuousLinearMap.ext fun u => ?_
    have := congrArg (fun L => L (S.symm u)) h0
    simpa using this
  have := eventually_vertical_zero hN'o hh'd hyN' (by simpa [hh'] using hy) hd' (by
    intro z hz hz0
    rw [hfd z hz]
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe, Function.comp_apply]
    rw [hSe]
    exact hvert _ hz hz0)
  filter_upwards [this] with s hs
  have : S (S.symm y + s • Pi.single (Fin.last d) 1) = (y.1, y.2 + s) := by
    rw [map_add, map_smul, hSe, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  simpa [hh', this] using hs

end LeblSCV.Dev

-- ===== Zero =====

/-! Properties of `F̂`: its zero set is `Y`, its zeros are generically simple, and no smooth
hypersurface piece lies in `{F̂ = 0, dF̂ = 0}`. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

namespace YSetup

variable {d : ℕ} (W : YSetup d)

lemma Fhat_zero_iff_of_Δ {y : (Fin d → ℂ) × ℂ} (hy : y ∈ W.Q) (hΔ : W.Δ y.1 ≠ 0) :
    W.Fhat y = 0 ↔ y ∈ W.Y := by
  classical
  rw [W.Fhat_eq hy hΔ]
  have hfin := W.XR_finite hy.1
  simp only [F0, dif_pos hfin, Finset.prod_eq_zero_iff, Set.Finite.mem_toFinset, sub_eq_zero]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb.2
  · intro hyY; exact ⟨y.2, ⟨hy.2, hyY⟩, rfl⟩

lemma G_slice_not_eventually_zero {z : Fin d → ℂ} (hz : z ∈ W.U') {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) W.ρ) : ¬ ∀ᶠ s in 𝓝 t, W.G (z, s) = 0 := by
  obtain ⟨R', hR', hR'O⟩ := exists_ball_slice_subset W.hO W.hρ.le (W.hbox z hz)
  have hgd : DifferentiableOn ℂ (fun s => W.G (z, s)) (ball 0 R') := by
    intro s hs
    exact ((W.hG _ (hR'O s hs)).differentiableAt (W.hO.mem_nhds (hR'O s hs))).comp s
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (z, s)) s) |>.differentiableWithinAt
  exact not_eventually_zero_of_sphere isOpen_ball (convex_ball _ _).isPreconnected
    (closedBall_subset_ball hR') hgd (W.sphere_ne hz) W.hρ t (ball_subset_ball hR'.le ht)

/-- A smooth hypersurface piece either projects onto an open set or contains a vertical
segment. -/
lemma proj_or_vertical {N : Set ((Fin d → ℂ) × ℂ)} (hN : IsOpen N)
    {h : (Fin d → ℂ) × ℂ → ℂ} (hh : DifferentiableOn ℂ h N) {y : (Fin d → ℂ) × ℂ}
    (hyN : y ∈ N) (hy : h y = 0) (hd : fderiv ℂ h y ≠ 0) :
    (∃ z₁ : Fin d → ℂ, ∃ δ₁ > 0, ∃ τ : (Fin d → ℂ) → ℂ,
        ∀ z ∈ ball z₁ δ₁, (z, τ z) ∈ N ∧ h (z, τ z) = 0) ∨
      (∀ᶠ s in 𝓝 (0 : ℂ), h (y.1, y.2 + s) = 0) := by
  by_cases hA : ∃ y₁ ∈ N, h y₁ = 0 ∧ fderiv ℂ h y₁ (0, 1) ≠ 0
  · obtain ⟨y₁, hy₁N, hy₁, hy₁d⟩ := hA
    obtain ⟨δ, ε, φ, hδ, hε, -, hφb, hbox, hiff⟩ := implicit_graph hN hh hy₁N hy₁ hy₁d
    refine Or.inl ⟨y₁.1, δ, hδ, φ, fun z hz => ⟨hbox ⟨hz, ball_subset_closedBall (hφb z hz)⟩,
      (hiff z hz _ (hφb z hz)).mpr rfl⟩⟩
  · push Not at hA
    exact Or.inr (eventually_vertical_zero_prod hN hh hyN hy hd hA)

/-- Points of `Y` with `Δ ≠ 0` are dense in `Y ∩ Q`. -/
lemma exists_near_Δ_ne {y : (Fin d → ℂ) × ℂ} (hyY : y ∈ W.Y) (hyQ : y ∈ W.Q)
    {V : Set ((Fin d → ℂ) × ℂ)} (hV : V ∈ 𝓝 y) :
    ∃ y' ∈ V ∩ W.Y ∩ W.Q, W.Δ y'.1 ≠ 0 := by
  set V' := interior (V ∩ W.Q) with hV'
  have hV'n : V' ∈ 𝓝 y := interior_mem_nhds.mpr (inter_mem hV (W.isOpen_Q.mem_nhds hyQ))
  obtain ⟨x', ⟨hx'Y, hx'V⟩, N, hNo, hx'N, h, hhd, hdh, hNiff⟩ :=
    W.hdense y hyY (W.Q_sub_O hyQ) V' hV'n
  set N₁ := N ∩ V' with hN₁
  have hN₁o : IsOpen N₁ := hNo.inter isOpen_interior
  have hV'sub : V' ⊆ V ∩ W.Q := interior_subset
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ w ∈ N₁, h w = 0 → W.Δ w.1 = 0 := by
    intro w hw hw0
    exact hcon w ⟨⟨(hV'sub hw.2).1, (hNiff w hw.1).mpr hw0⟩, (hV'sub hw.2).2⟩
  rcases proj_or_vertical hN₁o (hhd.mono inter_subset_left) ⟨hx'N, hx'V⟩
      ((hNiff x' hx'N).mp hx'Y) hdh with ⟨z₁, δ₁, hδ₁, τ, hτ⟩ | hvert
  · have hz₁N : (z₁, τ z₁) ∈ N₁ := (hτ z₁ (mem_ball_self hδ₁)).1
    have hz₁Q : (z₁, τ z₁) ∈ W.Q := (hV'sub hz₁N.2).2
    have hz₁U : z₁ ∈ W.U' := hz₁Q.1
    apply W.Δ_not_eventually_zero hz₁U
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ₁)] with z hz
    have := hcon' (z, τ z) (hτ z hz).1 (hτ z hz).2
    rw [Prod.fst] at this
    exact this
  · have hx'Q : x' ∈ W.Q := (hV'sub hx'V).2
    apply W.G_slice_not_eventually_zero hx'Q.1 hx'Q.2
    have hc : Continuous (fun s : ℂ => (x'.1, x'.2 + s)) := by fun_prop
    have hmem : ∀ᶠ s in 𝓝 (0 : ℂ), (x'.1, x'.2 + s) ∈ N₁ :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hN₁o.mem_nhds ⟨hx'N, hx'V⟩)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), W.G (x'.1, x'.2 + s) = 0 := by
      filter_upwards [hvert, hmem] with s hs hsN
      exact W.hYG _ ((hNiff _ hsN.1).mpr hs) (W.Q_sub_O (hV'sub hsN.2).2)
    have h3 := (continuous_add_left x'.2).continuousAt (x := (0 : ℂ))
    have : Tendsto (fun s : ℂ => s - x'.2) (𝓝 x'.2) (𝓝 0) := by
      have := ((continuous_sub_right x'.2).tendsto x'.2); simpa using this
    filter_upwards [this.eventually h2] with s hs
    simpa using hs

lemma Fhat_cont {y : (Fin d → ℂ) × ℂ} (hy : y ∈ W.Q) : ContinuousAt W.Fhat y :=
  (W.Fhat_diff y hy).differentiableAt (W.isOpen_Q.mem_nhds hy) |>.continuousAt

/-- `F̂` vanishes on `Y`. -/
lemma Fhat_zero_of_mem {y : (Fin d → ℂ) × ℂ} (hyY : y ∈ W.Y) (hyQ : y ∈ W.Q) : W.Fhat y = 0 := by
  by_contra hne
  have hev : ∀ᶠ w in 𝓝 y, W.Fhat w ≠ 0 := (W.Fhat_cont hyQ).eventually_ne hne
  obtain ⟨y', ⟨⟨hy'V, hy'Y⟩, hy'Q⟩, hΔ⟩ := W.exists_near_Δ_ne hyY hyQ hev
  exact hy'V ((W.Fhat_zero_iff_of_Δ hy'Q hΔ).mpr hy'Y)

/-- A uniform lower bound for `F̂` at the point `t₁ = 3ρ/4`. -/
lemma Fhat_lower {z : Fin d → ℂ} (hz : z ∈ W.U') :
    (min 1 (W.ρ / 4)) ^ W.m0 ≤ ‖W.Fhat (z, ((3 / 4 * W.ρ : ℝ) : ℂ))‖ := by
  classical
  set t₁ : ℂ := ((3 / 4 * W.ρ : ℝ) : ℂ) with ht₁
  have ht₁n : ‖t₁‖ = 3 / 4 * W.ρ := by
    rw [ht₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [W.hρ])]
  have ht₁b : t₁ ∈ ball (0 : ℂ) W.ρ := by rw [mem_ball_zero_iff, ht₁n]; linarith [W.hρ]
  set c := (min 1 (W.ρ / 4)) ^ W.m0 with hc
  have hc1 : min 1 (W.ρ / 4) ≤ 1 := min_le_left _ _
  have hc0 : 0 ≤ min 1 (W.ρ / 4) := le_min zero_le_one (by linarith [W.hρ])
  -- at points with `Δ ≠ 0`
  have hgood : ∀ z' ∈ W.U', W.Δ z' ≠ 0 → c ≤ ‖W.Fhat (z', t₁)‖ := by
    intro z' hz' hΔ
    have hyQ : ((z', t₁) : (Fin d → ℂ) × ℂ) ∈ W.Q := ⟨hz', ht₁b⟩
    rw [W.Fhat_eq (y := (z', t₁)) hyQ hΔ]
    have hfin := W.XR_finite hz'
    simp only [F0, dif_pos hfin]
    rw [norm_prod]
    have h1 : ∀ b ∈ hfin.toFinset, min 1 (W.ρ / 4) ≤ ‖t₁ - b‖ := by
      intro b hb
      rw [Set.Finite.mem_toFinset] at hb
      have hbG := W.hYG _ hb.2 (W.hbox z' hz' b (ball_subset_closedBall hb.1))
      have hbh := W.zero_mem_half hz' hb.1 hbG
      have := norm_sub_norm_le t₁ b
      exact (min_le_right _ _).trans (by linarith)
    calc c ≤ (min 1 (W.ρ / 4)) ^ hfin.toFinset.card := by
          refine pow_le_pow_of_le_one hc0 hc1 ?_
          rw [← Set.ncard_eq_toFinset_card _ hfin]; exact W.XR_ncard_le hz'
      _ = ∏ _b ∈ hfin.toFinset, min 1 (W.ρ / 4) := (Finset.prod_const _).symm
      _ ≤ ∏ b ∈ hfin.toFinset, ‖t₁ - b‖ := Finset.prod_le_prod (fun _ _ => hc0) h1
  by_cases hΔ : W.Δ z ≠ 0
  · exact hgood z hz hΔ
  · -- approximate by points with `Δ ≠ 0`
    have hcont : ContinuousAt (fun z' => W.Fhat (z', t₁)) z :=
      ContinuousAt.comp (g := W.Fhat) (f := fun z' : Fin d → ℂ => (z', t₁)) (x := z)
        (W.Fhat_cont (y := (z, t₁)) ⟨hz, ht₁b⟩) (by fun_prop)
    have hfreq : ∃ᶠ z' in 𝓝 z, z' ∈ W.U' ∧ W.Δ z' ≠ 0 := by
      have h1 := W.Δ_not_eventually_zero hz
      rw [Filter.not_eventually] at h1
      exact (h1.and_eventually (W.isOpen_U'.mem_nhds hz)).mono fun z' h' => ⟨h'.2, h'.1⟩
    have : ∃ᶠ z' in 𝓝 z, c ≤ ‖W.Fhat (z', t₁)‖ := hfreq.mono fun z' h' => hgood z' h'.1 h'.2
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ z' in 𝓝 z, ‖W.Fhat (z', t₁)‖ < c :=
      hcont.norm.eventually (gt_mem_nhds hlt)
    obtain ⟨z', h1, h2⟩ := (this.and_eventually hev).exists
    linarith

lemma lower_pos : 0 < (min 1 (W.ρ / 4)) ^ W.m0 :=
  pow_pos (lt_min one_pos (by linarith [W.hρ])) _

lemma slice_diff {z : Fin d → ℂ} (hz : z ∈ W.U') :
    DifferentiableOn ℂ (fun s => W.Fhat (z, s)) (ball (0 : ℂ) W.ρ) := by
  intro s hs
  have hQ : ((z, s) : (Fin d → ℂ) × ℂ) ∈ W.Q := ⟨hz, hs⟩
  exact ((W.Fhat_diff _ hQ).differentiableAt (W.isOpen_Q.mem_nhds hQ)).comp s
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (z, s)) s) |>.differentiableWithinAt

/-- Slices of `F̂` are not identically zero. -/
lemma Fhat_slice_not_eventually_zero {z : Fin d → ℂ} (hz : z ∈ W.U') {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) W.ρ) : ¬ ∀ᶠ s in 𝓝 t, W.Fhat (z, s) = 0 := by
  intro hev
  have han := (W.slice_diff hz).analyticOnNhd isOpen_ball
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected ht
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  have ht₁b : ((3 / 4 * W.ρ : ℝ) : ℂ) ∈ ball (0 : ℂ) W.ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [W.hρ])]
    linarith [W.hρ]
  have h1 := this ht₁b
  have h2 := W.Fhat_lower hz
  simp only [Pi.zero_apply] at h1
  rw [h1, norm_zero] at h2
  linarith [W.lower_pos]

/-- **Zeros of `F̂` lie in `Y`** (a Hurwitz-type argument). -/
lemma mem_of_Fhat_zero {y : (Fin d → ℂ) × ℂ} (hyQ : y ∈ W.Q) (h0 : W.Fhat y = 0) : y ∈ W.Y := by
  obtain ⟨z, t⟩ := y
  have hz : z ∈ W.U' := hyQ.1
  have ht : t ∈ ball (0 : ℂ) W.ρ := hyQ.2
  by_cases hΔ : W.Δ z ≠ 0
  · exact (W.Fhat_zero_iff_of_Δ (y := (z, t)) hyQ hΔ).mp h0
  refine W.hYclosed _ (W.Q_sub_O hyQ) fun V hV => ?_
  -- isolated zero in `t`
  have han : AnalyticAt ℂ (fun s => W.Fhat (z, s)) t :=
    (W.slice_diff hz).analyticAt (isOpen_ball.mem_nhds ht)
  have hiso : ∀ᶠ s in 𝓝[≠] t, W.Fhat (z, s) ≠ 0 :=
    han.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (W.Fhat_slice_not_eventually_zero hz ht)
  obtain ⟨ε₀, hε₀, hε₀s⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨ε₁, hε₁, hε₁V⟩ := Metric.mem_nhds_iff.mp hV
  have htρ : ‖t‖ < W.ρ := by simpa using ht
  set ε := min (min (ε₀ / 2) ε₁) ((W.ρ - ‖t‖) / 2) with hεdef
  have hε : 0 < ε := by
    have : 0 < W.ρ - ‖t‖ := by linarith
    positivity
  have hεε₀ : ε < ε₀ := by
    have := min_le_left (min (ε₀ / 2) ε₁) ((W.ρ - ‖t‖) / 2)
    have := min_le_left (ε₀ / 2) ε₁; linarith
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hερ : ε ≤ (W.ρ - ‖t‖) / 2 := min_le_right _ _
  have hcb : closedBall t ε ⊆ ball (0 : ℂ) W.ρ := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    rw [mem_ball_zero_iff]
    calc ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
      _ < W.ρ := by linarith
  have hslice : ∀ z' ∈ W.U', ∀ s ∈ closedBall t ε, ((z', s) : (Fin d → ℂ) × ℂ) ∈ W.Q :=
    fun z' hz' s hs => ⟨hz', hcb hs⟩
  have hsph : ∀ s ∈ sphere t ε, W.Fhat (z, s) ≠ 0 := by
    intro s hs
    refine hε₀s s ?_ ?_
    · rw [mem_ball, mem_sphere.mp hs]; exact hεε₀
    · intro hst; rw [mem_singleton_iff.mp hst] at hs; simp at hs; linarith
  obtain ⟨Zc, hZc, -, hcard, -⟩ := rootSum_one_eq_card W.isOpen_Q W.Fhat_diff hε
    (hslice z hz) hsph
  have htZ : t ∈ Zc := (hZc t).mpr ⟨mem_ball_self hε, h0⟩
  have hev := rootCount_eventually W.isOpen_Q W.Fhat_diff hε (hslice z hz) hsph
  have hfreq : ∃ᶠ z' in 𝓝 z, W.Δ z' ≠ 0 := by
    have h1 := W.Δ_not_eventually_zero hz
    rwa [Filter.not_eventually] at h1
  have hev2 : ∀ᶠ z' in 𝓝 z, z' ∈ W.U' := W.isOpen_U'.mem_nhds hz
  have hev3 : ∀ᶠ z' in 𝓝 z, z' ∈ ball z ε := isOpen_ball.mem_nhds (mem_ball_self hε)
  obtain ⟨z', hz'Δ, ⟨hz'1, hz'2, hz'3⟩, hz'U, hz'ball⟩ :=
    (hfreq.and_eventually (hev.and (hev2.and hev3))).exists
  obtain ⟨Z', hZ', -, hcard', -⟩ := rootSum_one_eq_card W.isOpen_Q W.Fhat_diff hε hz'1 hz'2
  rw [hz'3, hcard] at hcard'
  have hpos : 0 < Multiset.card Z' := by
    have : Multiset.card Zc = Multiset.card Z' := by exact_mod_cast hcard'
    rw [← this]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨t, htZ⟩
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hsball, hs0⟩ := (hZ' s).mp hs
  have hQ' : ((z', s) : (Fin d → ℂ) × ℂ) ∈ W.Q := hslice z' hz'U s (ball_subset_closedBall hsball)
  refine ⟨(z', s), hε₁V ?_, (W.Fhat_zero_iff_of_Δ (y := (z', s)) hQ' hz'Δ).mp hs0⟩
  rw [mem_ball, Prod.dist_eq]
  refine max_lt ?_ ?_
  · exact lt_of_lt_of_le (mem_ball.mp hz'ball) hεε₁
  · exact lt_of_lt_of_le (mem_ball.mp hsball) hεε₁

/-- **Generic simplicity**: where `Δ ≠ 0`, zeros of `F̂` are simple in `t`. -/
lemma Fhat_simple {z : Fin d → ℂ} (hz : z ∈ W.U') (hΔ : W.Δ z ≠ 0) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) W.ρ) (h0 : W.Fhat (z, t) = 0) :
    fderiv ℂ W.Fhat (z, t) (0, 1) ≠ 0 := by
  classical
  have hQ : ((z, t) : (Fin d → ℂ) × ℂ) ∈ W.Q := ⟨hz, ht⟩
  rw [← deriv_slice_eq ((W.Fhat_diff _ hQ).differentiableAt (W.isOpen_Q.mem_nhds hQ))]
  have hfin := W.XR_finite hz
  set fs := hfin.toFinset with hfs
  have hloc : (fun s => W.Fhat (z, s)) =ᶠ[𝓝 t] zprod fs.val := by
    filter_upwards [isOpen_ball.mem_nhds ht] with s hs
    rw [W.Fhat_eq (y := (z, s)) ⟨hz, hs⟩ hΔ]
    simp only [F0, dif_pos hfin, zprod, ← hfs]
    exact Finset.prod_eq_multiset_prod fs _
  rw [hloc.deriv_eq]
  have htY : ((z, t) : (Fin d → ℂ) × ℂ) ∈ W.Y := (W.Fhat_zero_iff_of_Δ (y := (z, t)) hQ hΔ).mp h0
  have htfs : t ∈ fs.val := by
    rw [Finset.mem_val, hfs, Set.Finite.mem_toFinset]; exact ⟨ht, htY⟩
  rw [deriv_zprod_ne_zero_iff htfs]
  exact Multiset.count_eq_one_of_mem fs.nodup htfs

/-- **KEY**: no smooth hypersurface piece lies in `{F̂ = 0, dF̂ = 0}`. -/
lemma no_singular_piece {N : Set ((Fin d → ℂ) × ℂ)} (hN : IsOpen N) (hNQ : N ⊆ W.Q)
    {h : (Fin d → ℂ) × ℂ → ℂ} (hh : DifferentiableOn ℂ h N) {y : (Fin d → ℂ) × ℂ}
    (hyN : y ∈ N) (hy : h y = 0) (hd : fderiv ℂ h y ≠ 0)
    (hsing : ∀ w ∈ N, h w = 0 → W.Fhat w = 0 ∧ fderiv ℂ W.Fhat w = 0) : False := by
  rcases proj_or_vertical hN hh hyN hy hd with ⟨z₁, δ₁, hδ₁, τ, hτ⟩ | hvert
  · have hz₁Q : (z₁, τ z₁) ∈ W.Q := hNQ (hτ z₁ (mem_ball_self hδ₁)).1
    apply W.Δ_not_eventually_zero hz₁Q.1
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ₁)] with z hz
    obtain ⟨hzN, hz0⟩ := hτ z hz
    have hzQ : (z, τ z) ∈ W.Q := hNQ hzN
    obtain ⟨hF0, hdF0⟩ := hsing _ hzN hz0
    by_contra hΔ
    exact W.Fhat_simple hzQ.1 hΔ hzQ.2 hF0 (by rw [hdF0]; rfl)
  · have hyQ := hNQ hyN
    apply W.Fhat_slice_not_eventually_zero hyQ.1 hyQ.2
    have hc : Continuous (fun s : ℂ => (y.1, y.2 + s)) := by fun_prop
    have hmem : ∀ᶠ s in 𝓝 (0 : ℂ), (y.1, y.2 + s) ∈ N :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hN.mem_nhds hyN)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), W.Fhat (y.1, y.2 + s) = 0 := by
      filter_upwards [hvert, hmem] with s hs hsN using (hsing _ hsN hs).1
    have : Tendsto (fun s : ℂ => s - y.2) (𝓝 y.2) (𝓝 0) := by
      have := ((continuous_sub_right y.2).tendsto y.2); simpa using this
    filter_upwards [this.eventually h2] with s hs
    simpa using hs

end YSetup

end LeblSCV.Dev

-- ===== Chart =====

/-! A linear chart `(Fin d → ℂ) × ℂ ≃ ℂ^{d+1}` sending the vertical direction `(0,1)` to a given
vector `v`. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

/-- The linear map `(z', t) ↦ insertNth j 0 z' + t • v`. -/
noncomputable def chartLin {d : ℕ} (j : Fin (d + 1)) (v : Fin (d + 1) → ℂ) :
    ((Fin d → ℂ) × ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ) where
  toFun q := (split j).symm (q.1, 0) + q.2 • v
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    rw [show ((a.1 + b.1, (0 : ℂ)) : (Fin d → ℂ) × ℂ) = (a.1, 0) + (b.1, 0) by simp, map_add]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
    rw [show ((c • a.1, (0 : ℂ)) : (Fin d → ℂ) × ℂ) = c • (a.1, 0) by simp, map_smul]

lemma chartLin_injective {d : ℕ} {j : Fin (d + 1)} {v : Fin (d + 1) → ℂ} (hv : v j ≠ 0) :
    Function.Injective (chartLin j v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, s⟩ h
  have hj := congrFun h j
  simp [chartLin] at hj
  rcases hj with h0 | h0
  · subst h0
    simp only [chartLin, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at h
    have : (a, (0 : ℂ)) = 0 := (split j).symm.injective (by rw [h, map_zero])
    simp only [Prod.mk_eq_zero, and_true] at this
    simp [this]
  · exact absurd h0 hv

/-- The chart as a continuous linear equivalence. -/
noncomputable def chartL {d : ℕ} (j : Fin (d + 1)) (v : Fin (d + 1) → ℂ) (hv : v j ≠ 0) :
    ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ) :=
  (LinearMap.linearEquivOfInjective (chartLin j v) (chartLin_injective hv)
    (by simp)).toContinuousLinearEquiv

@[simp] lemma chartL_apply {d : ℕ} (j : Fin (d + 1)) (v : Fin (d + 1) → ℂ) (hv : v j ≠ 0)
    (q : (Fin d → ℂ) × ℂ) : chartL j v hv q = (split j).symm (q.1, 0) + q.2 • v := rfl

lemma chartL_zero_one {d : ℕ} (j : Fin (d + 1)) (v : Fin (d + 1) → ℂ) (hv : v j ≠ 0) :
    chartL j v hv ((0 : Fin d → ℂ), (1 : ℂ)) = v := by
  simp only [chartL_apply, one_smul]
  rw [show (((0 : Fin d → ℂ), (0 : ℂ)) : (Fin d → ℂ) × ℂ) = 0 from rfl, map_zero, zero_add]

end LeblSCV.Dev

-- ===== Good =====

/-! A good local defining function for a hypervariety: `X = {F = 0}` near `p`, and no smooth
hypersurface piece lies in `{F = 0, dF = 0}`. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

/-- Construction of the Weierstrass box. -/
lemma exists_WSetup {d : ℕ} {O : Set ((Fin d → ℂ) × ℂ)} (hO : IsOpen O)
    {G : (Fin d → ℂ) × ℂ → ℂ} (hG : DifferentiableOn ℂ G O) (h00 : ((0 : Fin d → ℂ), (0 : ℂ)) ∈ O)
    (hline : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), G (0, t) = 0) :
    ∃ W : WSetup d, W.O = O ∧ W.G = G := by
  have hT : IsOpen {t : ℂ | ((0 : Fin d → ℂ), t) ∈ O} := hO.preimage (by fun_prop)
  have hgd : DifferentiableOn ℂ (fun t => G (0, t)) {t : ℂ | ((0 : Fin d → ℂ), t) ∈ O} :=
    fun t ht => ((hG _ ht).differentiableAt (hO.mem_nhds ht)).comp t
      (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => ((0 : Fin d → ℂ), t)) t) |>.differentiableWithinAt
  have han : AnalyticAt ℂ (fun t => G (0, t)) 0 := hgd.analyticAt (hT.mem_nhds h00)
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G (0, t) ≠ 0 :=
    han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hline
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hne)
  obtain ⟨ρ₁, hρ₁, hρ₁s⟩ := Metric.isOpen_iff.mp hT 0 h00
  set ρ := min (ρ₀ / 2) (ρ₁ / 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρρ₀ : ρ < ρ₀ := by have := min_le_left (ρ₀ / 2) (ρ₁ / 2); linarith
  have hρρ₁ : ρ < ρ₁ := by have := min_le_right (ρ₀ / 2) (ρ₁ / 2); linarith
  have hsl0 : ∀ t ∈ closedBall (0 : ℂ) ρ, ((0 : Fin d → ℂ), t) ∈ O := fun t ht =>
    hρ₁s (closedBall_subset_ball hρρ₁ ht)
  have hsph0 : ∀ t ∈ sphere (0 : ℂ) ρ, G (0, t) ≠ 0 := by
    intro t ht
    have htn : ‖t‖ = ρ := by simpa using ht
    refine hρ₀s t (by rw [mem_ball, dist_zero_right, htn]; exact hρρ₀) ?_
    intro h0; rw [mem_singleton_iff.mp h0] at ht; simp at ht; linarith
  set K : Set ℂ := closedBall (0 : ℂ) ρ \ ball (0 : ℂ) (ρ / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  set P : Set ((Fin d → ℂ) × ℂ) := {w | w ∈ O ∧ G w ≠ 0} with hP
  have hPo : IsOpen P := hG.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hK0 : ∀ t ∈ K, ((0 : Fin d → ℂ), t) ∈ P := by
    intro t ht
    refine ⟨hsl0 t ht.1, hρ₀s t ?_ ?_⟩
    · have := mem_closedBall.mp ht.1
      exact mem_ball.mpr (lt_of_le_of_lt this hρρ₀)
    · intro h0
      rw [mem_singleton_iff.mp h0] at ht
      exact ht.2 (mem_ball_self (by linarith))
  have hev := (eventually_slice_mem hO (isCompact_closedBall _ _) hsl0).and
    ((eventually_slice_mem hPo hKc hK0).and (rootCount_eventually hO hG hρ hsl0 hsph0))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨⟨O, hO, G, hG, δ, ρ, hδ, hρ, fun z hz => (hδs z hz).1, ?_, ?_⟩, rfl, rfl⟩
  · intro z hz t h1 h2
    refine ((hδs z hz).2.1 t ⟨mem_closedBall.mpr (by simpa using h2), ?_⟩).2
    simp only [mem_ball, dist_zero_right, not_lt]; exact h1
  · intro z hz
    exact (hδs z hz).2.2.2.2

lemma subvariety_local_iff {n : ℕ} {U X : Set (Fin n → ℂ)} (hX : IsSubvariety U X)
    {p : Fin n → ℂ} (hp : p ∈ U) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∃ 𝓕 : Set ((Fin n → ℂ) → ℂ),
      (∀ f ∈ 𝓕, DifferentiableOn ℂ f W) ∧ ∀ z ∈ W, z ∈ X ↔ ∀ f ∈ 𝓕, f z = 0 := by
  obtain ⟨W, hWo, hpW, hWU, 𝓕, h𝓕d, h𝓕eq⟩ := hX.2.2 p hp
  refine ⟨W, hWo, hpW, hWU, 𝓕, h𝓕d, fun z hz => ?_⟩
  have := Set.ext_iff.mp h𝓕eq z
  simp only [mem_inter_iff, mem_setOf_eq] at this
  exact ⟨fun hzX => (this.mp ⟨hz, hzX⟩).2, fun h' => (this.mpr ⟨hz, h'⟩).2⟩

/-- **Good local defining function** for a hypervariety. -/
theorem exists_good_defining {d : ℕ} {U X : Set (Fin (d + 1) → ℂ)} (hX : IsSubvariety U X)
    (hpure : IsPureCodim X 1) {p : Fin (d + 1) → ℂ} (hp : p ∈ X) :
    ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∃ F : (Fin (d + 1) → ℂ) → ℂ, DifferentiableOn ℂ F W ∧ (∀ z ∈ W, z ∈ X ↔ F z = 0) ∧
        ∀ (N : Set (Fin (d + 1) → ℂ)), IsOpen N → N ⊆ W →
          ∀ (h : (Fin (d + 1) → ℂ) → ℂ), DifferentiableOn ℂ h N → ∀ y ∈ N, h y = 0 →
            fderiv ℂ h y ≠ 0 → ¬ ∀ w ∈ N, h w = 0 → F w = 0 ∧ fderiv ℂ F w = 0 := by
  have hpU : p ∈ U := hX.2.1 hp
  obtain ⟨W₀, hW₀o, hpW₀, hW₀U, 𝓕, h𝓕d, hXW₀⟩ := subvariety_local_iff hX hpU
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.isOpen_iff.mp hW₀o p hpW₀
  set B₀ := ball p r₀ with hB₀
  -- some defining function is not identically zero on `B₀`
  have hnot : ∃ f ∈ 𝓕, ∃ w ∈ B₀, f w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hreg : IsRegularPointOfDim X p (d + 1) :=
      isRegularPointOfDim_full hr₀ (fun z hz => (hXW₀ z (hr₀W hz)).mpr fun f hf => hcon f hf z hz)
    have := hpure p (d + 1) hreg
    push_cast at this; omega
  obtain ⟨f, hf𝓕, w, hwB, hfw⟩ := hnot
  have hfB : DifferentiableOn ℂ f B₀ := (h𝓕d f hf𝓕).mono hr₀W
  have hfp : f p = 0 := (hXW₀ p hpW₀).mp hp f hf𝓕
  set v := w - p with hv
  have hv0 : v ≠ 0 := by
    intro h0; rw [hv, sub_eq_zero] at h0; subst h0; exact hfw hfp
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  set L := chartL j v hj with hL
  set Ψ : (Fin d → ℂ) × ℂ → (Fin (d + 1) → ℂ) := fun q => p + L q with hΨ
  set Ψi : (Fin (d + 1) → ℂ) → (Fin d → ℂ) × ℂ := fun y => L.symm (y - p) with hΨi
  have hΨΨi : ∀ y, Ψ (Ψi y) = y := fun y => by simp [hΨ, hΨi]
  have hΨiΨ : ∀ q, Ψi (Ψ q) = q := fun q => by simp [hΨ, hΨi]
  have hΨc : Continuous Ψ := continuous_const.add L.continuous
  have hΨic : Continuous Ψi := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hΨd : ∀ q, HasFDerivAt Ψ (L : (Fin d → ℂ) × ℂ →L[ℂ] (Fin (d + 1) → ℂ)) q := fun q =>
    L.hasFDerivAt.const_add p
  have hΨid : ∀ y, HasFDerivAt Ψi (L.symm : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ) y :=
    fun y => by
      have := L.symm.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
  -- the Weierstrass box
  set O := Ψ ⁻¹' B₀ with hOdef
  have hOo : IsOpen O := isOpen_ball.preimage hΨc
  set G := f ∘ Ψ with hGdef
  have hGd : DifferentiableOn ℂ G O := fun q hq =>
    ((hfB _ hq).differentiableAt (isOpen_ball.mem_nhds hq)).comp q (hΨd q).differentiableAt
      |>.differentiableWithinAt
  have hΨ0t : ∀ t : ℂ, Ψ ((0 : Fin d → ℂ), t) = p + t • v := by
    intro t
    simp only [hΨ, hL, chartL_apply]
    rw [show (((0 : Fin d → ℂ), (0 : ℂ)) : (Fin d → ℂ) × ℂ) = 0 from rfl, map_zero, zero_add]
  have h00 : ((0 : Fin d → ℂ), (0 : ℂ)) ∈ O := by
    show Ψ (0, 0) ∈ B₀; rw [hΨ0t, zero_smul, add_zero]; exact mem_ball_self hr₀
  have hline : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), G (0, t) = 0 := by
    intro hev
    apply hfw
    refine eq_zero_of_line_eventually_zero isOpen_ball (convex_ball p r₀) hfB (mem_ball_self hr₀)
      hwB ?_
    filter_upwards [hev] with t ht
    simpa [hGdef, hΨ0t] using ht
  obtain ⟨W₁, hW₁O, hW₁G⟩ := exists_WSetup hOo hGd h00 hline
  have hOW₀ : ∀ y ∈ O, Ψ y ∈ W₀ := fun y hy => hr₀W hy
  have hfdL : ∀ (h : (Fin (d + 1) → ℂ) → ℂ) (y : Fin (d + 1) → ℂ),
      fderiv ℂ h y ≠ 0 → (fderiv ℂ h y).comp (L : (Fin d → ℂ) × ℂ →L[ℂ] (Fin (d + 1) → ℂ)) ≠ 0 := by
    intro h y hne h0
    apply hne
    refine ContinuousLinearMap.ext fun u => ?_
    have := congrArg (fun T => T (L.symm u)) h0
    simpa using this
  have hfdLi : ∀ (h : (Fin d → ℂ) × ℂ → ℂ) (q : (Fin d → ℂ) × ℂ),
      fderiv ℂ h q ≠ 0 →
        (fderiv ℂ h q).comp (L.symm : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ) ≠ 0 := by
    intro h q hne h0
    apply hne
    refine ContinuousLinearMap.ext fun u => ?_
    have := congrArg (fun T => T (L u)) h0
    simpa using this
  let WY : YSetup d :=
    { W₁ with
      Y := Ψ ⁻¹' X
      hYG := by
        intro y hyY hyO
        rw [hW₁O] at hyO; rw [hW₁G]
        exact (hXW₀ _ (hOW₀ y hyO)).mp hyY f hf𝓕
      hYclosed := by
        intro y hyO hcl
        rw [hW₁O] at hyO
        show Ψ y ∈ X
        refine (hXW₀ _ (hOW₀ y hyO)).mpr fun g hg => ?_
        by_contra hne
        have hgc : ContinuousAt (g ∘ Ψ) y :=
          ((h𝓕d g hg _ (hOW₀ y hyO)).differentiableAt (hW₀o.mem_nhds (hOW₀ y hyO))).continuousAt.comp
            hΨc.continuousAt
        have hev : ∀ᶠ y' in 𝓝 y, g (Ψ y') ≠ 0 ∧ y' ∈ O :=
          (hgc.eventually_ne hne).and (hOo.mem_nhds hyO)
        obtain ⟨y', ⟨hy'1, hy'2⟩, hy'Y⟩ := hcl _ hev
        exact hy'1 ((hXW₀ _ (hOW₀ y' hy'2)).mp hy'Y g hg)
      hLE := by
        intro x hxY hxO N hN hxN h hh hYN hd
        set No := Ψi ⁻¹' N with hNo
        have hNoo : IsOpen No := hN.preimage hΨic
        have hxNo : Ψ x ∈ No := by simp [hNo, hΨiΨ, hxN]
        set ho := h ∘ Ψi with hho
        have hhod : DifferentiableOn ℂ ho No := fun z hz =>
          ((hh _ hz).differentiableAt (hN.mem_nhds hz)).comp z (hΨid z).differentiableAt
            |>.differentiableWithinAt
        have hXho : ∀ z ∈ X ∩ No, ho z = 0 := by
          rintro z ⟨hzX, hzN⟩
          exact hYN _ ⟨show Ψ (Ψi z) ∈ X by rw [hΨΨi]; exact hzX, hzN⟩
        have hdo : fderiv ℂ ho (Ψ x) ≠ 0 := by
          have hx' : Ψi (Ψ x) ∈ N := by rw [hΨiΨ]; exact hxN
          rw [(((hh _ hx').differentiableAt (hN.mem_nhds hx')).hasFDerivAt.comp _
            (hΨid _)).fderiv]
          rw [hΨiΨ]
          exact hfdLi h x hd
        obtain ⟨-, N', hN'o, hxN', hN'sub, hN'iff⟩ :=
          hyper_eq_zeroSet hX hpure hxY hNoo hxNo hhod hXho hdo
        refine ⟨Ψ ⁻¹' N', hN'o.preimage hΨc, hxN', fun z hz => ?_, fun z hz => ?_⟩
        · have := hN'sub hz; simpa [hNo, hΨiΨ] using this
        · show Ψ z ∈ X ↔ h z = 0
          rw [hN'iff _ hz]; simp [hho, hΨiΨ]
      hdense := by
        intro x hxY hxO V hV
        have hVo : Ψi ⁻¹' V ∈ 𝓝 (Ψ x) := by
          refine hΨic.continuousAt.preimage_mem_nhds ?_
          rw [hΨiΨ]; exact hV
        obtain ⟨q, ⟨hqX, hqV⟩, k, hk⟩ := exists_regular_near (d + 1) hX (Ψ x) hxY _ hVo
        have hkd : k = d := by
          have := hpure q k hk; push_cast at this; omega
        rw [hkd] at hk
        obtain ⟨Nq, hq, hNqo, hqNq, hhq, hNqiff, hdq⟩ := exists_defining_of_isRegularPointOfDim hk
        refine ⟨Ψi q, ⟨show Ψ (Ψi q) ∈ X by rw [hΨΨi]; exact hqX, hqV⟩, Ψ ⁻¹' Nq,
          hNqo.preimage hΨc, by simp [hΨΨi, hqNq], hq ∘ Ψ, ?_, ?_, ?_⟩
        · intro z hz
          exact ((hhq _ hz).differentiableAt (hNqo.mem_nhds hz)).comp z (hΨd z).differentiableAt
            |>.differentiableWithinAt
        · have hqN' : Ψ (Ψi q) ∈ Nq := by rw [hΨΨi]; exact hqNq
          rw [(((hhq _ hqN').differentiableAt (hNqo.mem_nhds hqN')).hasFDerivAt.comp _
            (hΨd _)).fderiv, hΨΨi]
          exact hfdL hq q hdq
        · intro z hz
          exact hNqiff _ hz }
  have hWYO : WY.O = O := hW₁O
  set Wo := Ψi ⁻¹' WY.Q with hWo
  have hWoo : IsOpen Wo := WY.isOpen_Q.preimage hΨic
  set F := WY.Fhat ∘ Ψi with hF
  have hFd : DifferentiableOn ℂ F Wo := fun z hz =>
    ((WY.Fhat_diff _ hz).differentiableAt (WY.isOpen_Q.mem_nhds hz)).comp z (hΨid z).differentiableAt
      |>.differentiableWithinAt
  have hFΨ : ∀ q, F (Ψ q) = WY.Fhat q := fun q => by simp [hF, hΨiΨ]
  have hpWo : p ∈ Wo := by
    show Ψi p ∈ WY.Q
    have : Ψi p = 0 := by simp [hΨi]
    rw [this]
    exact ⟨mem_ball_self WY.hδ, mem_ball_self WY.hρ⟩
  refine ⟨Wo, hWoo, hpWo, ?_, F, hFd, ?_, ?_⟩
  · intro z hz
    have h1 : Ψi z ∈ O := hWYO ▸ WY.Q_sub_O hz
    have h2 := hOW₀ _ h1
    rw [hΨΨi] at h2
    exact hW₀U h2
  · intro z hz
    have hzY : z ∈ X ↔ Ψi z ∈ WY.Y := by
      show z ∈ X ↔ Ψ (Ψi z) ∈ X
      rw [hΨΨi]
    rw [hzY]
    exact ⟨fun h => WY.Fhat_zero_of_mem h hz, fun h => WY.mem_of_Fhat_zero hz h⟩
  · intro N hN hNW h hh y hyN hy hd hsing
    set NP := Ψ ⁻¹' N with hNP
    have hNPo : IsOpen NP := hN.preimage hΨc
    have hNPQ : NP ⊆ WY.Q := fun q hq => by
      have := hNW hq; simpa [hWo, hΨiΨ] using this
    have hyNP : Ψi y ∈ NP := by simp [hNP, hΨΨi, hyN]
    refine WY.no_singular_piece hNPo hNPQ (h := h ∘ Ψ) ?_ hyNP ?_ ?_ ?_
    · intro q hq
      exact ((hh _ hq).differentiableAt (hN.mem_nhds hq)).comp q (hΨd q).differentiableAt
        |>.differentiableWithinAt
    · simp [hΨΨi, hy]
    · have hyN' : Ψ (Ψi y) ∈ N := by rw [hΨΨi]; exact hyN
      rw [(((hh _ hyN').differentiableAt (hN.mem_nhds hyN')).hasFDerivAt.comp _ (hΨd _)).fderiv,
        hΨΨi]
      exact hfdL h y hd
    · intro q hq hq0
      obtain ⟨h1, h2⟩ := hsing _ hq hq0
      refine ⟨by rw [← hFΨ]; exact h1, ?_⟩
      have hFeq : WY.Fhat = F ∘ Ψ := funext fun q => (hFΨ q).symm
      have hΨq : Ψ q ∈ Wo := hNW hq
      rw [hFeq, (((hFd _ hΨq).differentiableAt (hWoo.mem_nhds hΨq)).hasFDerivAt.comp _
        (hΨd q)).fderiv, h2]
      simp

end LeblSCV.Dev

-- ===== Main =====

/-! Theorem 6.6.5: the singular set of a hypervariety. -/

open Complex Metric Set Filter Topology
open scoped Real ContDiff

namespace LeblSCV.Dev

open LeblSCV.Varieties

/-- The property "no smooth hypersurface piece inside `{F = 0, dF = 0}`". -/
def NoSingPiece {d : ℕ} (W : Set (Fin (d + 1) → ℂ)) (F : (Fin (d + 1) → ℂ) → ℂ) : Prop :=
  ∀ (N : Set (Fin (d + 1) → ℂ)), IsOpen N → N ⊆ W →
    ∀ (h : (Fin (d + 1) → ℂ) → ℂ), DifferentiableOn ℂ h N → ∀ y ∈ N, h y = 0 →
      fderiv ℂ h y ≠ 0 → ¬ ∀ w ∈ N, h w = 0 → F w = 0 ∧ fderiv ℂ F w = 0

lemma split_symm_decomp {d : ℕ} (j : Fin (d + 1)) (u' : Fin d → ℂ) (a b : ℂ) :
    (split j).symm (u', a) = (split j).symm (u', b) + (a - b) • Pi.single j 1 := by
  rw [← split_symm_zero_one j, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- **KL**: at a regular point, the good defining function has nonzero differential. -/
lemma fderiv_ne_zero_of_regular {d : ℕ} {X W : Set (Fin (d + 1) → ℂ)} (hW : IsOpen W)
    {F : (Fin (d + 1) → ℂ) → ℂ} (hFd : DifferentiableOn ℂ F W)
    (hXF : ∀ z ∈ W, z ∈ X ↔ F z = 0) (hkey : NoSingPiece W F) {z : Fin (d + 1) → ℂ}
    (hzW : z ∈ W) (hreg : IsRegularPointOfDim X z d) : fderiv ℂ F z ≠ 0 := by
  obtain ⟨N₁, h, hN₁o, hzN₁, hhd, hN₁iff, hdh⟩ := exists_defining_of_isRegularPointOfDim hreg
  have hzX : z ∈ X := hreg.1
  have hNo : IsOpen (N₁ ∩ W) := hN₁o.inter hW
  obtain ⟨j, δ, ε, φ, hδ, hε, hφd, hφb, hbox, hiff⟩ :=
    exists_graph_of_fderiv_ne hNo ⟨hzN₁, hzW⟩ (hhd.mono inter_subset_left)
      ((hN₁iff z hzN₁).mp hzX) hdh
  set w₀ := Fin.removeNth j z with hw₀
  have hzeq : Fin.insertNth j (z j) w₀ = z := by simp [hw₀, Fin.insertNth_eq_iff]
  have hφw₀ : φ w₀ = z j := by
    have := hiff w₀ (mem_ball_self hδ) (z j) (mem_ball_self hε)
    rw [hzeq] at this
    exact (this.mp ((hN₁iff z hzN₁).mp hzX)).symm
  -- `F` vanishes on the box exactly on the graph
  have hFiff : ∀ w ∈ ball w₀ δ, ∀ s ∈ ball (z j) ε,
      F (Fin.insertNth j s w) = 0 ↔ s = φ w := by
    intro w hw s hs
    have hm := hbox w hw s (ball_subset_closedBall hs)
    rw [← hXF _ hm.2, hN₁iff _ hm.1, hiff w hw s hs]
  intro hF0
  -- the vertical function
  set O₂ : Set ((Fin d → ℂ) × ℂ) := {q | q.1 ∈ ball w₀ δ ∧ φ q.1 + q.2 ∈ ball (z j) ε} with hO₂
  have hφc : ContinuousOn φ (ball w₀ δ) := hφd.continuousOn
  have hO₂o : IsOpen O₂ := by
    have h1 : IsOpen (Prod.fst ⁻¹' ball w₀ δ : Set ((Fin d → ℂ) × ℂ)) :=
      isOpen_ball.preimage continuous_fst
    have h2 : ContinuousOn (fun q : (Fin d → ℂ) × ℂ => φ q.1 + q.2) (Prod.fst ⁻¹' ball w₀ δ) :=
      (hφc.comp continuous_fst.continuousOn (fun q hq => hq)).add continuous_snd.continuousOn
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  set Ψ₂ : (Fin d → ℂ) × ℂ → (Fin (d + 1) → ℂ) := fun q => Fin.insertNth j (φ q.1 + q.2) q.1
    with hΨ₂
  set G₂ := F ∘ Ψ₂ with hG₂
  have hlin : Differentiable ℂ (fun p : (Fin d → ℂ) × ℂ =>
      (Fin.insertNth j p.2 p.1 : Fin (d + 1) → ℂ)) := (split j).symm.differentiable
  have hΨ₂d : ∀ q ∈ O₂, DifferentiableAt ℂ Ψ₂ q := by
    intro q hq
    have h1 : DifferentiableAt ℂ (fun q : (Fin d → ℂ) × ℂ => (q.1, φ q.1 + q.2)) q := by
      refine differentiableAt_fst.prodMk (DifferentiableAt.add ?_ differentiableAt_snd)
      exact ((hφd _ hq.1).differentiableAt (isOpen_ball.mem_nhds hq.1)).comp q differentiableAt_fst
    exact (hlin _).comp q h1
  have hΨ₂W : ∀ q ∈ O₂, Ψ₂ q ∈ W := fun q hq => (hbox q.1 hq.1 _ (ball_subset_closedBall hq.2)).2
  have hG₂d : DifferentiableOn ℂ G₂ O₂ := fun q hq =>
    ((hFd _ (hΨ₂W q hq)).differentiableAt (hW.mem_nhds (hΨ₂W q hq))).comp q (hΨ₂d q hq)
      |>.differentiableWithinAt
  have hG₂iff : ∀ q ∈ O₂, G₂ q = 0 ↔ q.2 = 0 := by
    intro q hq
    simp only [hG₂, Function.comp_apply, hΨ₂]
    rw [hFiff q.1 hq.1 _ hq.2]
    constructor <;> intro h <;> linear_combination h
  -- the derivative of `G₂` in `s` is `∂_j F`
  have hG₂der : ∀ q ∈ O₂, fderiv ℂ G₂ q (0, 1) = fderiv ℂ F (Ψ₂ q) (Pi.single j 1) := by
    intro q hq
    rw [← deriv_slice_eq ((hG₂d q hq).differentiableAt (hO₂o.mem_nhds hq))]
    have h1 : HasDerivAt (fun s : ℂ => Ψ₂ (q.1, s)) (Pi.single j 1) q.2 := by
      have : (fun s : ℂ => Ψ₂ (q.1, s)) = fun s => (split j).symm (q.1, φ q.1 + q.2) +
          (s - q.2) • Pi.single j 1 := by
        funext s
        simp only [hΨ₂]
        rw [show (Fin.insertNth j (φ q.1 + s) q.1 : Fin (d + 1) → ℂ) =
          (split j).symm (q.1, φ q.1 + s) from rfl, split_symm_decomp j q.1 (φ q.1 + s) (φ q.1 + q.2)]
        congr 2; ring
      rw [this]
      simpa using ((hasDerivAt_id q.2).sub_const q.2).smul_const (Pi.single j (1 : ℂ))
        |>.const_add ((split j).symm (q.1, φ q.1 + q.2))
    have hFq := (hFd _ (hΨ₂W q hq)).differentiableAt (hW.mem_nhds (hΨ₂W q hq))
    have : HasDerivAt (fun s => G₂ (q.1, s)) (fderiv ℂ F (Ψ₂ q) (Pi.single j 1)) q.2 :=
      hFq.hasFDerivAt.comp_hasDerivAt q.2 (by simpa using h1)
    exact this.deriv
  -- counting at `w₀`
  set ε₂ := ε / 2 with hε₂
  have hε₂p : 0 < ε₂ := by positivity
  have hslice : ∀ w ∈ ball w₀ δ, (∀ s ∈ closedBall (0 : ℂ) ε₂, (w, s) ∈ O₂) ↔
      ∀ s ∈ closedBall (0 : ℂ) ε₂, φ w + s ∈ ball (z j) ε := by
    intro w hw
    exact ⟨fun h s hs => (h s hs).2, fun h s hs => ⟨hw, h s hs⟩⟩
  have hsl₀ : ∀ s ∈ closedBall (0 : ℂ) ε₂, (w₀, s) ∈ O₂ := by
    intro s hs
    refine ⟨mem_ball_self hδ, ?_⟩
    rw [hφw₀, mem_ball, dist_eq_norm, add_sub_cancel_left]
    have := mem_closedBall_zero_iff.mp hs
    linarith
  have hsph : ∀ w, (∀ s ∈ closedBall (0 : ℂ) ε₂, (w, s) ∈ O₂) → ∀ s ∈ sphere (0 : ℂ) ε₂, G₂ (w, s) ≠ 0 := by
    intro w hw s hs h0
    have := (hG₂iff (w, s) (hw s (sphere_subset_closedBall hs))).mp h0
    simp only at this
    rw [this] at hs; simp at hs; linarith
  obtain ⟨Z₀, hZ₀, hZ₀d, hZ₀c, -⟩ := rootSum_one_eq_card hO₂o hG₂d hε₂p hsl₀ (hsph w₀ hsl₀)
  have hall : ∀ w, (∀ s ∈ closedBall (0 : ℂ) ε₂, (w, s) ∈ O₂) → ∀ (Z : Multiset ℂ),
      (∀ a, a ∈ Z ↔ a ∈ ball (0 : ℂ) ε₂ ∧ G₂ (w, a) = 0) → ∀ a ∈ Z, a = 0 := by
    intro w hw Z hZ a ha
    obtain ⟨ha1, ha2⟩ := (hZ a).mp ha
    exact (hG₂iff (w, a) (hw a (ball_subset_closedBall ha1))).mp ha2
  have h0Z₀ : (0 : ℂ) ∈ Z₀ := (hZ₀ 0).mpr ⟨mem_ball_self hε₂p,
    (hG₂iff (w₀, 0) (hsl₀ 0 (mem_closedBall_self hε₂p.le))).mpr rfl⟩
  have hq₀ : Ψ₂ (w₀, 0) = z := by
    simp only [hΨ₂, add_zero, hφw₀]; exact hzeq
  have hcount₀ : Z₀.count 0 ≠ 1 := by
    intro h1
    apply (hZ₀d 0 h0Z₀).mpr h1
    rw [hG₂der _ (hsl₀ 0 (mem_closedBall_self hε₂p.le)), hq₀, hF0]
    simp
  have hcard₀ : 2 ≤ Multiset.card Z₀ := by
    have h1 := Multiset.count_eq_card.mpr (fun b hb => (hall w₀ hsl₀ Z₀ hZ₀ b hb).symm)
    have h2 := Multiset.count_pos.mpr h0Z₀
    omega
  have hev := rootCount_eventually hO₂o hG₂d hε₂p hsl₀ (hsph w₀ hsl₀)
  obtain ⟨δ', hδ', hδ's⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev.and (isOpen_ball.mem_nhds (mem_ball_self hδ) : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ δ))
  -- `∂_j F` vanishes along the graph
  have hpartial : ∀ w ∈ ball w₀ δ', fderiv ℂ F (Ψ₂ (w, 0)) (Pi.single j 1) = 0 := by
    intro w hw
    obtain ⟨⟨hw1, hw2, hw3⟩, hwδ⟩ := hδ's w hw
    obtain ⟨Z, hZ, hZd, hZc, -⟩ := rootSum_one_eq_card hO₂o hG₂d hε₂p hw1 hw2
    have hcardeq : Multiset.card Z = Multiset.card Z₀ := by
      exact_mod_cast hZc.symm.trans (hw3.trans hZ₀c)
    have hZall := hall w hw1 Z hZ
    have h0Z : (0 : ℂ) ∈ Z := by
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card Z)
      rw [← hZall a ha]; exact ha
    have hc : Z.count 0 = Multiset.card Z :=
      Multiset.count_eq_card.mpr (fun b hb => (hZall b hb).symm)
    have hne1 : Z.count 0 ≠ 1 := by omega
    rw [← hG₂der _ (hw1 0 (mem_closedBall_self hε₂p.le))]
    by_contra hne
    exact hne1 ((hZd 0 h0Z).mp hne)
  -- hence `dF = 0` along the graph
  set Φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w => Fin.insertNth j (φ w) w with hΦ
  have hΦeq : ∀ w, Ψ₂ (w, 0) = Φ w := fun w => by simp [hΨ₂, hΦ]
  have hΦd : ∀ w ∈ ball w₀ δ, HasFDerivAt Φ ((split j).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ _).prod (fderiv ℂ φ w))) w := by
    intro w hw
    have hφw : DifferentiableAt ℂ φ w := (hφd w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    exact (split j).symm.hasFDerivAt.comp w ((hasFDerivAt_id w).prodMk hφw.hasFDerivAt)
  have hΦW : ∀ w ∈ ball w₀ δ, Φ w ∈ W := fun w hw =>
    (hbox w hw _ (ball_subset_closedBall (hφb w hw))).2
  have hFΦ : ∀ w ∈ ball w₀ δ, F (Φ w) = 0 := fun w hw => (hFiff w hw _ (hφb w hw)).mpr rfl
  have hdF : ∀ w ∈ ball w₀ δ', fderiv ℂ F (Φ w) = 0 := by
    intro w hw
    have hwδ : w ∈ ball w₀ δ := (hδ's w hw).2
    set A := fderiv ℂ F (Φ w) with hA
    have hFw := (hFd _ (hΦW w hwδ)).differentiableAt (hW.mem_nhds (hΦW w hwδ))
    have hcomp := hFw.hasFDerivAt.comp w (hΦd w hwδ)
    have hzero : fderiv ℂ (F ∘ Φ) w = 0 := by
      have : (F ∘ Φ) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hwδ] with u hu using hFΦ u hu
      rw [this.fderiv_eq]; simp
    rw [hcomp.fderiv] at hzero
    have hj0 : A (Pi.single j 1) = 0 := by rw [hA, ← hΦeq]; exact hpartial w hw
    refine ContinuousLinearMap.ext fun u => ?_
    have hu : u = (split j).symm (Fin.removeNth j u, u j) := by
      simp [Fin.insertNth_eq_iff]
    rw [hu, split_symm_decomp j _ (u j) (fderiv ℂ φ w (Fin.removeNth j u)), map_add, map_smul, hj0,
      smul_zero, add_zero]
    have := congrArg (fun T => T (Fin.removeNth j u)) hzero
    simpa using this
  -- contradiction with the key property
  set N' : Set (Fin (d + 1) → ℂ) := {y | Fin.removeNth j y ∈ ball w₀ δ' ∧ y j ∈ ball (z j) ε} ∩
    (N₁ ∩ W) with hN'
  have hN'o : IsOpen N' := by
    have h1 : Continuous (fun y : Fin (d + 1) → ℂ => Fin.removeNth j y) := by
      unfold Fin.removeNth; fun_prop
    refine IsOpen.inter ?_ hNo
    exact IsOpen.inter (s := {y : Fin (d + 1) → ℂ | Fin.removeNth j y ∈ ball w₀ δ'})
      (t := {y : Fin (d + 1) → ℂ | y j ∈ ball (z j) ε}) (isOpen_ball.preimage h1)
      (isOpen_ball.preimage (continuous_apply j))
  have hzN' : z ∈ N' := ⟨⟨mem_ball_self hδ', mem_ball_self hε⟩, hzN₁, hzW⟩
  refine hkey N' hN'o (fun y hy => hy.2.2) h (hhd.mono fun y hy => hy.2.1) z hzN'
    ((hN₁iff z hzN₁).mp hzX) hdh ?_
  intro y hy hy0
  have hyδ : Fin.removeNth j y ∈ ball w₀ δ := (hδ's _ hy.1.1).2
  have hyeq : y = Fin.insertNth j (y j) (Fin.removeNth j y) := by simp [Fin.insertNth_eq_iff]
  have hyj : y j = φ (Fin.removeNth j y) := by
    have := hiff _ hyδ (y j) hy.1.2
    rw [← hyeq] at this
    exact this.mp hy0
  have hyΦ : y = Φ (Fin.removeNth j y) := by
    rw [hΦ]; simp only; rw [← hyj]; exact hyeq
  rw [hyΦ]
  exact ⟨hFΦ _ hyδ, hdF _ hy.1.1⟩

lemma fderiv_eq_zero_of_partials {d : ℕ} {L : (Fin d → ℂ) →L[ℂ] ℂ}
    (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_coord_fderiv_ne hne
  exact hi (h i)

/-- **Theorem 6.6.5** (Lebl). -/
theorem singular_set_of_hypervariety' {n : ℕ} {U X : Set (Fin n → ℂ)}
    (hX : IsSubvariety U X) (hpure : IsPureCodim X 1) :
    IsSubvariety U (singularPoints X) ∧ IsDimLE (singularPoints X) ((n : ℤ) - 2) := by
  have hsingX : singularPoints X ⊆ X := fun z hz => hz.1
  cases n with
  | zero =>
    have hXe : X = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      intro hp
      have := hpure p 0 (isRegularPointOfDim_zero_dim hp)
      push_cast at this
    have hse : singularPoints X = ∅ := Set.subset_empty_iff.mp (hXe ▸ hsingX)
    rw [hse]
    refine ⟨⟨hX.1, empty_subset _, fun p hp => ⟨U, hX.1, hp, subset_rfl, {fun _ => 1},
      fun f hf => by rw [mem_singleton_iff.mp hf]; exact differentiableOn_const 1, ?_⟩⟩, ?_⟩
    · ext z; simp
    · intro q k hk; exact absurd hk.1 (Set.notMem_empty q)
  | succ d =>
    refine ⟨⟨hX.1, hsingX.trans hX.2.1, fun p hp => ?_⟩, ?_⟩
    · by_cases hpX : p ∈ X
      · obtain ⟨W, hWo, hpW, hWU, F, hFd, hXF, hkey⟩ := exists_good_defining hX hpure hpX
        refine ⟨W, hWo, hpW, hWU,
          insert F (range fun i : Fin (d + 1) => fun z => fderiv ℂ F z (Pi.single i 1)), ?_, ?_⟩
        · intro f hf
          rcases mem_insert_iff.mp hf with rfl | ⟨i, rfl⟩
          · exact hFd
          · exact differentiableOn_fderiv_apply hWo hFd _
        · ext z
          simp only [mem_inter_iff, mem_setOf_eq, mem_insert_iff, mem_range, forall_eq_or_imp,
            forall_exists_index, forall_apply_eq_imp_iff]
          constructor
          · rintro ⟨hzW, hzX, hzreg⟩
            refine ⟨hzW, (hXF z hzW).mp hzX, fun i => ?_⟩
            by_contra hne
            have hd : fderiv ℂ F z ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
            have := hyper_eq_zeroSet hX hpure hzX hWo hzW hFd
              (fun y hy => (hXF y hy.2).mp hy.1) hd
            exact hzreg ⟨d, this.1⟩
          · rintro ⟨hzW, hF0, hpart⟩
            have hzX : z ∈ X := (hXF z hzW).mpr hF0
            refine ⟨hzW, hzX, fun ⟨k, hk⟩ => ?_⟩
            have hkd : k = d := by have := hpure z k hk; push_cast at this; omega
            rw [hkd] at hk
            exact fderiv_ne_zero_of_regular hWo hFd hXF hkey hzW hk
              (fderiv_eq_zero_of_partials hpart)
      · obtain ⟨W₀, hW₀o, hpW₀, hW₀U, 𝓕, h𝓕d, hXW₀⟩ := subvariety_local_iff hX hp
        obtain ⟨g, hg, hgp⟩ : ∃ g ∈ 𝓕, g p ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hpX ((hXW₀ p hpW₀).mpr hcon)
        set W := {z | z ∈ W₀ ∧ g z ≠ 0} with hW
        have hWo : IsOpen W := (h𝓕d g hg).continuousOn.isOpen_inter_preimage hW₀o isOpen_ne
        refine ⟨W, hWo, ⟨hpW₀, hgp⟩, fun z hz => hW₀U hz.1, {fun _ => 1},
          fun f hf => by rw [mem_singleton_iff.mp hf]; exact differentiableOn_const 1, ?_⟩
        ext z
        simp only [mem_inter_iff, mem_setOf_eq, mem_singleton_iff, forall_eq, one_ne_zero,
          and_false, iff_false, not_and]
        intro hz hzs
        exact hz.2 ((hXW₀ z hz.1).mp (hsingX hzs) g hg)
    · intro q k hk
      have hqs : q ∈ singularPoints X := hk.1
      have hkle : k ≤ d + 1 := by
        obtain ⟨-, m, e, -⟩ := hk
        have := Fintype.card_congr e; simp at this; omega
      have hk1 : k ≠ d + 1 := by
        intro hkn
        rw [hkn] at hk
        obtain ⟨O, hO, hqO, hOs⟩ := exists_open_of_isRegularPointOfDim_full hk
        obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO q hqO
        exact hqs.2 ⟨d + 1, isRegularPointOfDim_full hr (fun z hz => hsingX (hOs (hrO hz)))⟩
      have hk2 : k ≠ d := by
        intro hkd
        rw [hkd] at hk
        obtain ⟨N₁, h, hN₁o, hqN₁, hhd, hN₁iff, hdh⟩ := exists_defining_of_isRegularPointOfDim hk
        obtain ⟨W, hWo, hqW, -, F, hFd, hXF, hkey⟩ := exists_good_defining hX hpure hqs.1
        refine hkey (N₁ ∩ W) (hN₁o.inter hWo) inter_subset_right h (hhd.mono inter_subset_left)
          q ⟨hqN₁, hqW⟩ ((hN₁iff q hqN₁).mp hqs) hdh ?_
        intro w hw hw0
        have hws : w ∈ singularPoints X := (hN₁iff w hw.1).mpr hw0
        refine ⟨(hXF w hw.2).mp hws.1, ?_⟩
        by_contra hne
        have := hyper_eq_zeroSet hX hpure hws.1 hWo hw.2 hFd (fun y hy => (hXF y hy.2).mp hy.1) hne
        exact hws.2 ⟨d, this.1⟩
      push_cast
      omega

end LeblSCV.Dev

open LeblSCV.Varieties in
theorem solution {n : ℕ} {U X : Set (Fin n → ℂ)}
    (hX : IsSubvariety U X) (hpure : IsPureCodim X 1) :
    IsSubvariety U (singularPoints X) ∧ IsDimLE (singularPoints X) ((n : ℤ) - 2) :=
  LeblSCV.Dev.singular_set_of_hypervariety' hX hpure
