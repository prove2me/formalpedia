-- Prove2me | solution 1 for FiniteEnergyPlane.exists_radial_chart_of_positive_source
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:44:35.816565+00:00
-- url     : https://prove2.me/submissions/eb127ab0-07a4-4bc8-a8a2-9079c04de820

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_22.hex_27.Thm_FiniteEnergyPlane_exists_contDiff_det_fderiv_eq
import Theorems.hex_92.hex_16.Thm_FiniteEnergyPlane_exists_contDiff_fderiv_eq_im_conj_sub
import Theorems.hex_b7.hex_a4.Thm_FiniteEnergyPlane_fderiv_eq_smul_id_of_im_conj_eq
import Theorems.hex_b0.hex_c1.Thm_FiniteEnergyPlane_fderiv_mul_eq_det_smul_of_im_conj_eq
import Theorems.hex_b0.hex_a7.Thm_FiniteEnergyPlane_exists_pos_mul_norm_sq_le_det_mul_inner_add_inner
import Theorems.hex_1e.hex_8d.Thm_FiniteEnergyPlane_exists_pos_bilin_apply_of_coercive_fderiv
import Theorems.hex_42.hex_17.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_bijective_fderiv
import Theorems.hex_5a.hex_02.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_eqOn_closedBall



/-! Sketch of `exists_radial_chart_of_positive_source` over published children. -/
namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The area pairing with the Hamiltonian field `(∂ₜF, -∂ₛF)` is `dF`. -/
theorem lrc_im_conj_hamiltonian (F : ℂ → ℝ) (z v : ℂ) :
    (starRingEnd ℂ (⟨dt F z, -ds F z⟩ : ℂ) * v).im = fderiv ℝ F z v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp only [ds, dt, Complex.mul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul]
  ring

theorem lrc_fderiv_hamiltonian_antisymm (F G : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ F z (⟨dt G z, -ds G z⟩ : ℂ) = -fderiv ℝ G z (⟨dt F z, -ds F z⟩ : ℂ) := by
  rw [← lrc_im_conj_hamiltonian F, ← lrc_im_conj_hamiltonian G]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem lrc_contDiff_hamiltonian {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => (⟨dt F z, -ds F z⟩ : ℂ)) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
  have h1 : ContDiff ℝ ∞ (fun z => dt F z) := hD.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun z => ds F z) := hD.clm_apply contDiff_const
  have : (fun z => (⟨dt F z, -ds F z⟩ : ℂ)) =
      fun z => ((dt F z : ℝ) : ℂ) + ((-ds F z : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2.neg).mul contDiff_const)

theorem lrc_trace_det_smul_id (c : ℝ) :
    LinearMap.trace ℝ ℂ ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = c + c ∧
      LinearMap.det ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = c * c := by
  have hc : ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = c • LinearMap.id := by
    ext z <;> simp
  rw [hc, map_smul, LinearMap.trace_id, LinearMap.det_smul, LinearMap.det_id,
    Complex.finrank_real_complex]
  constructor
  · simp; ring
  · ring

/-- The real bilinear form `β u v = D Re(ū v) + Re(conj (A u) · A v)`. -/
noncomputable def lrcRe : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ) ∘L
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem lrcRe_apply (u v : ℂ) : lrcRe u v = (starRingEnd ℂ u * v).re := rfl

theorem lrcRe_self (u : ℂ) : lrcRe u u = ‖u‖ ^ 2 := by
  rw [lrcRe_apply, Complex.conj_mul']; norm_cast

theorem lrcRe_comm (u v : ℂ) : lrcRe u v = lrcRe v u := by
  simp only [lrcRe_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

set_option maxHeartbeats 1600000 in
theorem exists_radial_chart_of_positive_source_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ)
    (hX0 : X z₀ = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a + b)
    (hdet : LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a * b) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      (∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧
        LinearMap.trace ℝ ℂ
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' + b' ∧
        LinearMap.det
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' * b') ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) W ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, fderiv ℝ φ ζ ((c : ℂ) * ζ) =
          LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) •
            (X (φ ζ) + (⟨dt h (φ ζ), -ds h (φ ζ)⟩ : ℂ)) := by
  classical
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ X z₀ with hA
  set D : ℝ := a * b with hDdef
  set T : ℝ := a + b with hTdef
  have hD : 0 < D := mul_pos ha hb
  have hT : 0 < T := add_pos ha hb
  -- the divergence of `X`
  set f : ℂ → ℝ := fun z => LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) with hfdef
  have hf : ContDiff ℝ ∞ f := by
    let trL : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ ℂ).comp (ContinuousLinearMap.coeLM ℝ))
    have h1 : ContDiff ℝ ∞ (fun z => trL (fderiv ℝ X z)) :=
      trL.contDiff.comp (hX.fderiv_right (m := ∞) le_rfl)
    exact h1
  have hfz₀ : f z₀ = T := htr
  -- area-normalizing map and primitive
  obtain ⟨ψ, hψ, hψ0, hψdet⟩ := exists_contDiff_det_fderiv_eq f hf z₀
  obtain ⟨g₀, hg₀, hg₀d⟩ := exists_contDiff_fderiv_eq_im_conj_sub ψ X hψ hX hψdet
  set g : ℂ → ℝ := fun z => g₀ z - g₀ z₀ with hgdef
  have hg : ContDiff ℝ ∞ g := hg₀.sub contDiff_const
  have hgd : ∀ z v, fderiv ℝ g z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im := by
    intro z v; rw [hgdef, fderiv_sub_const]; exact hg₀d z v
  have hgz₀ : g z₀ = 0 := sub_self _
  set Y₀ : ℂ → ℂ := fun z => X z + (⟨dt g z, -ds g z⟩ : ℂ) with hY₀def
  have hY₀ : ContDiff ℝ ∞ Y₀ := hX.add (lrc_contDiff_hamiltonian hg)
  have harea₀ : ∀ z v, (starRingEnd ℂ (Y₀ z) * v).im =
      (1 / 2 : ℝ) * (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im := by
    intro z v
    simp only [hY₀def, map_add, add_mul, Complex.add_im, lrc_im_conj_hamiltonian, hgd]
    ring
  have hlin := fderiv_eq_smul_id_of_im_conj_eq Y₀ ψ z₀ (1 / 2)
    (hY₀.differentiable (by simp) z₀) (hψ.of_le (by simp)) hψ0
    (Eventually.of_forall harea₀)
  rw [hψdet z₀, hfz₀] at hlin
  set lam : ℝ := 1 / 2 * T with hlam
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hY₀z₀ : Y₀ z₀ = 0 := by
    have h1 : ∀ v, fderiv ℝ g z₀ v = 0 := by
      intro v; rw [hgd, hψ0, hX0]; simp
    apply Complex.ext <;> simp [hY₀def, hX0, ds, dt, h1]
  -- the quadratic form
  set β : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := D • lrcRe + lrcRe.bilinearComp A A with hβdef
  have hβ : ∀ u v, β u v = D * lrcRe u v + lrcRe (A u) (A v) := by
    intro u v; simp [hβdef, ContinuousLinearMap.bilinearComp_apply]
  have hβcomm : ∀ u v, β u v = β v u := by
    intro u v; rw [hβ, hβ, lrcRe_comm u, lrcRe_comm (A u)]
  have hβself : ∀ u, D * ‖u‖ ^ 2 ≤ β u u := by
    intro u; rw [hβ, lrcRe_self, lrcRe_self]; nlinarith [sq_nonneg ‖A u‖]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℝ, Q = fun z => β (z - z₀) (z - z₀) := ⟨_, rfl⟩
  have hQ : ContDiff ℝ ∞ Q := by
    rw [hQdef]
    have hs : ContDiff ℝ ∞ (fun z : ℂ => z - z₀) := contDiff_id.sub contDiff_const
    exact (β.contDiff.comp hs).clm_apply hs
  have hQd : ∀ z v, fderiv ℝ Q z v = 2 * β (z - z₀) v := by
    intro z v
    have hs : HasFDerivAt (fun z : ℂ => z - z₀) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const z₀
    have := β.hasFDerivAt_of_bilinear hs hs
    rw [hQdef, this.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    have := hβcomm v (z - z₀)
    linarith
  have hQlow : ∀ z, D * ‖z - z₀‖ ^ 2 ≤ Q z := fun z => by rw [hQdef]; exact hβself _
  have hQz₀ : Q z₀ = 0 := by rw [hQdef]; simp
  -- positivity of `Q` along `X` and `Y₀` near `z₀`
  obtain ⟨κ, hκ, hκA⟩ := exists_pos_mul_norm_sq_le_det_mul_inner_add_inner A
    (by rw [hA, htr]; exact hT) (by rw [hA, hdet]; exact hD)
  obtain ⟨δ₁, hδ₁, hXpos⟩ := exists_pos_bilin_apply_of_coercive_fderiv X z₀
    (hX.differentiable (by simp) z₀) hX0 β κ hκ (by
      intro w
      have h1 := hκA w
      rw [hdet] at h1
      simp only [Complex.inner] at h1
      show κ * ‖w‖ ^ 2 ≤ β w (A w)
      rw [hβ, lrcRe_apply, lrcRe_apply, mul_comm ((starRingEnd ℂ) w),
        mul_comm ((starRingEnd ℂ) (A w))]
      linarith)
  obtain ⟨δ₂, hδ₂, hYpos⟩ := exists_pos_bilin_apply_of_coercive_fderiv Y₀ z₀
    (hY₀.differentiable (by simp) z₀) hY₀z₀ β (lam * D) (mul_pos hlam0 hD) (by
      intro w
      rw [hlin]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul,
        smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hβself w) hlam0.le
      linarith)
  -- radii
  obtain ⟨RW, hRW, hRWsub⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨Rg, hRg, hRgε⟩ := Metric.continuousAt_iff.1 hg.continuous.continuousAt ε hε
  obtain ⟨Rf, hRf, hRfT⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt T hT
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = min (min δ₁ δ₂) (min (RW / 2) (min Rg Rf)) := ⟨_, rfl⟩
  have hR : 0 < R := by
    rw [hRdef]; exact lt_min (lt_min hδ₁ hδ₂) (lt_min (half_pos hRW) (lt_min hRg hRf))
  have hRδ₁ : R ≤ δ₁ := by rw [hRdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hRδ₂ : R ≤ δ₂ := by rw [hRdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hRRW : R ≤ RW / 2 := by rw [hRdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hRRg : R ≤ Rg := by
    rw [hRdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRRf : R ≤ Rf := by
    rw [hRdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgsmall : ∀ z, ‖z - z₀‖ < R → |g z| < ε := by
    intro z hz
    have := hRgε (show dist z z₀ < Rg by rw [dist_eq_norm]; linarith)
    rwa [Real.dist_eq, hgz₀, sub_zero] at this
  have hfpos : ∀ z, ‖z - z₀‖ < R → 0 < f z := by
    intro z hz
    have := hRfT (show dist z z₀ < Rf by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq, hfz₀] at this
    linarith [(abs_lt.1 this).1]
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = D * R ^ 2 / 4 := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; positivity
  have hQsmall : ∀ z, Q z ≤ q → ‖z - z₀‖ < R := by
    intro z hz
    by_contra H
    push_neg at H
    have h3 : R ^ 2 ≤ ‖z - z₀‖ ^ 2 := pow_le_pow_left₀ hR.le H 2
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    have h5 : 0 < D * R ^ 2 := mul_pos hD (pow_pos hR 2)
    linarith [hQlow z]
  -- the cutoff
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun t => Real.smoothTransition ((q / 2 - t) / (q / 4)) :=
    ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ1 : ∀ t, t ≤ q / 4 → χ t = 1 := by
    intro t ht; rw [hχdef]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hχ0 : ∀ t, q / 2 ≤ t → χ t = 0 := by
    intro t ht; rw [hχdef]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hχb : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := by
    intro t; rw [hχdef]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℝ, h = fun z => χ (Q z) * g z := ⟨_, rfl⟩
  have hh : ContDiff ℝ ∞ h := by rw [hhdef]; exact (hχs.comp hQ).mul hg
  have hdh : ∀ z, fderiv ℝ h z =
      χ (Q z) • fderiv ℝ g z + g z • (deriv χ (Q z) • fderiv ℝ Q z) := by
    intro z
    have hχd : HasDerivAt χ (deriv χ (Q z)) (Q z) :=
      (hχs.differentiable (by simp) (Q z)).hasDerivAt
    have h1 : HasFDerivAt (fun z => χ (Q z)) (deriv χ (Q z) • fderiv ℝ Q z) z :=
      hχd.comp_hasFDerivAt z (hQ.differentiable (by simp) z).hasFDerivAt
    have h2 := h1.mul (hg.differentiable (by simp) z).hasFDerivAt
    rw [hhdef]; exact h2.fderiv
  -- where the cutoff is one
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ, U = {z | Q z < q / 4} := ⟨_, rfl⟩
  have hUo : IsOpen U := by rw [hUdef]; exact isOpen_lt hQ.continuous continuous_const
  have hz₀U : z₀ ∈ U := by rw [hUdef]; show Q z₀ < q / 4; rw [hQz₀]; positivity
  have hUq : ∀ z ∈ U, Q z ≤ q := by
    intro z hz; rw [hUdef] at hz; have : Q z < q / 4 := hz; linarith
  have hhU : ∀ z ∈ U, h z = g z := by
    intro z hz; rw [hUdef] at hz
    rw [hhdef]; show χ (Q z) * g z = g z; rw [hχ1 _ (le_of_lt hz), one_mul]
  have hfdU : ∀ z ∈ U, fderiv ℝ h z = fderiv ℝ g z := fun z hz =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hUo.mem_nhds hz) hhU)
  have hYU : ∀ z ∈ U, X z + (⟨dt h z, -ds h z⟩ : ℂ) = Y₀ z := by
    intro z hz; simp only [hY₀def, dt, ds, hfdU z hz]
  have hUW : U ⊆ W := by
    intro z hz
    apply hRWsub
    rw [mem_ball, dist_eq_norm]
    linarith [hQsmall z (hUq z hz)]
  -- the sign of `dQ` along `X` and along the modified field
  have hpos : ∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
      0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
    intro z hz hne
    have hwR := hQsmall z hz
    have hw0 : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hX' := hXpos z hw0 (lt_of_lt_of_le hwR hRδ₁)
    have hY' := hYpos z hw0 (lt_of_lt_of_le hwR hRδ₂)
    simp only [hY₀def, map_add] at hY'
    refine ⟨lt_of_lt_of_le (mul_pos hD (pow_pos hw0 2)) (hQlow z), ?_, ?_⟩
    · rw [hQd]; linarith
    · have hJQ : fderiv ℝ Q z (⟨dt Q z, -ds Q z⟩ : ℂ) = 0 := by
        have := lrc_fderiv_hamiltonian_antisymm Q Q z; linarith
      have hJh : fderiv ℝ Q z (⟨dt h z, -ds h z⟩ : ℂ) =
          χ (Q z) * fderiv ℝ Q z (⟨dt g z, -ds g z⟩ : ℂ) := by
        rw [lrc_fderiv_hamiltonian_antisymm Q h, hdh z]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          hJQ, lrc_fderiv_hamiltonian_antisymm g Q]
        ring
      rw [map_add, hJh, hQd, hQd]
      obtain ⟨hc0, hc1⟩ := hχb (Q z)
      rcases le_total (χ (Q z)) (1 / 2) with hc | hc
      · nlinarith [mul_nonneg (sub_nonneg.2 hc) hX'.le, mul_nonneg hc0 hY'.le]
      · nlinarith [mul_nonneg (sub_nonneg.2 hc) hY'.le, mul_nonneg (sub_nonneg.2 hc1) hX'.le]
  -- the linearization at `z₀`
  have hDY : fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ =
      lam • ContinuousLinearMap.id ℝ ℂ := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hUo.mem_nhds hz₀U) hYU), hlin]
  -- the chart
  have hbij : Function.Bijective (fderiv ℝ ψ z₀) := by
    have hu : IsUnit (LinearMap.det (fderiv ℝ ψ z₀ : ℂ →ₗ[ℝ] ℂ)) := by
      rw [hψdet, hfz₀]; exact isUnit_iff_ne_zero.2 hT.ne'
    exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hu)
  obtain ⟨O, W', ginv, hO, hz₀O, hOU, hW', hψOW', hgW'O, hleft, hright, hginv, -⟩ :=
    exists_contDiffOn_inverse_of_bijective_fderiv ψ hψ z₀ hbij U (hUo.mem_nhds hz₀U)
  have h0W' : (0 : ℂ) ∈ W' := hψ0 ▸ hψOW' hz₀O
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := Metric.isOpen_iff.1 hW' 0 h0W'
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ε₀ / 2 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact half_pos hε₀
  have hcb : closedBall (0 : ℂ) r ⊆ W' :=
    (closedBall_subset_ball (by rw [hrdef]; exact half_lt_self hε₀)).trans hε₀sub
  have hφ₁ : ContDiffOn ℝ ∞ (fun u : ℂ => ginv (r • u)) (closedBall 0 1) := by
    refine hginv.comp (contDiff_id.const_smul r).contDiffOn ?_
    intro u hu
    apply hcb
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hu
  obtain ⟨G₁, hG₁, -, hG₁eq⟩ :=
    exists_contDiff_hasCompactSupport_eqOn_closedBall (fun u : ℂ => ginv (r • u)) hφ₁
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun ζ => G₁ (r⁻¹ • ζ) := ⟨_, rfl⟩
  have hφ : ContDiff ℝ ∞ φ := by rw [hφdef]; exact hG₁.comp (contDiff_id.const_smul _)
  have hφeq : ∀ ζ ∈ closedBall (0 : ℂ) r, φ ζ = ginv ζ := by
    intro ζ hζ
    have h1 : r⁻¹ • ζ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hζ ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr]
      linarith
    rw [hφdef]; show G₁ (r⁻¹ • ζ) = ginv ζ
    rw [hG₁eq h1]; simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hinv : ∀ ζ ∈ ball (0 : ℂ) r, ψ (φ ζ) = ζ := by
    intro ζ hζ
    rw [hφeq ζ (ball_subset_closedBall hζ)]
    exact hright ζ (hcb (ball_subset_closedBall hζ))
  have hφU : ∀ ζ ∈ ball (0 : ℂ) r, φ ζ ∈ U := by
    intro ζ hζ
    rw [hφeq ζ (ball_subset_closedBall hζ)]
    exact hOU (hgW'O (hcb (ball_subset_closedBall hζ)))
  have hφ0 : φ 0 = z₀ := by
    rw [hφeq 0 (mem_closedBall_self hr.le)]
    calc ginv 0 = ginv (ψ z₀) := by rw [hψ0]
      _ = z₀ := hleft z₀ hz₀O
  have hdetψ : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ ψ (φ ζ) : ℂ →ₗ[ℝ] ℂ) := by
    intro ζ hζ
    rw [hψdet]
    exact hfpos _ (hQsmall _ (hUq _ (hφU ζ hζ)))
  have hareaY : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v : ℂ,
      (starRingEnd ℂ (X (φ ζ) + (⟨dt h (φ ζ), -ds h (φ ζ)⟩ : ℂ)) * v).im =
        (1 / 2 : ℝ) * (starRingEnd ℂ (ψ (φ ζ)) * fderiv ℝ ψ (φ ζ) v).im := by
    intro ζ hζ v
    rw [hYU _ (hφU ζ hζ)]
    exact harea₀ _ v
  have hchart := fderiv_mul_eq_det_smul_of_im_conj_eq
    (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) ψ φ (1 / 2) r (hψ.of_le (by simp))
    (hφ.of_le (by simp)) hinv hdetψ hareaY
  refine ⟨h, Q, q, hh, hQ, hq, ?_, ?_, ?_, ?_, ?_, hQz₀, hpos, ?_, ?_⟩
  · exact (isCompact_closedBall z₀ R).of_isClosed_subset
      (isClosed_le hQ.continuous continuous_const)
      (fun z hz => by rw [mem_closedBall, dist_eq_norm]; exact (hQsmall z hz).le)
  · intro z hz
    apply hRWsub
    rw [mem_ball, dist_eq_norm]
    linarith [hQsmall z hz]
  · have hsupp : Function.support h ⊆ {z | Q z ≤ q / 2} := by
      intro z hz
      by_contra H
      have H' : q / 2 < Q z := lt_of_not_ge H
      apply hz
      rw [hhdef]; show χ (Q z) * g z = 0
      rw [hχ0 _ (le_of_lt H'), zero_mul]
    refine (closure_minimal hsupp (isClosed_le hQ.continuous continuous_const)).trans ?_
    intro z hz
    show Q z < q
    have : Q z ≤ q / 2 := hz
    exact lt_of_le_of_lt this (half_lt_self hq)
  · intro z
    rw [hhdef]; show |χ (Q z) * g z| < ε
    by_cases H : Q z < q / 2
    · have hzR := hQsmall z (by linarith)
      have hgz := hgsmall z hzR
      obtain ⟨hc0, hc1⟩ := hχb (Q z)
      rw [abs_mul, abs_of_nonneg hc0]
      nlinarith [abs_nonneg (g z)]
    · push_neg at H
      rw [hχ0 _ H, zero_mul, abs_zero]; exact hε
  · rw [hhdef]; show χ (Q z₀) * g z₀ = 0; rw [hgz₀, mul_zero]
  · refine ⟨lam, lam, hlam0, hlam0, ?_, ?_⟩
    · rw [hDY]; exact (lrc_trace_det_smul_id lam).1
    · rw [hDY]; exact (lrc_trace_det_smul_id lam).2
  · refine ⟨φ, 1 / 2, r, by norm_num, hr, hφ, hφ0, ?_, ?_, fun ζ hζ => (hchart ζ hζ).1,
      fun ζ hζ => (hchart ζ hζ).2⟩
    · intro x hx y hy hxy
      rw [← hinv x hx, ← hinv y hy, hxy]
    · exact fun ζ hζ => hUW (hφU ζ hζ)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ)
    (hX0 : X z₀ = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a + b)
    (hdet : LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a * b) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      (∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧
        LinearMap.trace ℝ ℂ
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' + b' ∧
        LinearMap.det
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' * b') ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) W ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, fderiv ℝ φ ζ ((c : ℂ) * ζ) =
          LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) •
            (X (φ ζ) + (⟨dt h (φ ζ), -ds h (φ ζ)⟩ : ℂ)) :=
  exists_radial_chart_of_positive_source_aux X hX z₀ hX0 a b ha hb htr hdet W hW ε hε
