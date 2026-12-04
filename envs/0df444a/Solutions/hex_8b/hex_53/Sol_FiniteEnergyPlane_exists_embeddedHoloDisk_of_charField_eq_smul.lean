-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embeddedHoloDisk_of_charField_eq_smul
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T21:37:49.757969+00:00
-- url     : https://prove2.me/submissions/8d938efc-066d-472d-b7e1-9f0c0bffdee4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_c2.hex_ba.Thm_FiniteEnergyPlane_dbarJ_exp_smul_eq_zero_of_liouville
import Theorems.hex_b0.hex_f3.Thm_FiniteEnergyPlane_energy_exp_smul_lt_top_of_liouville_eq
import Theorems.hex_9c.hex_3b.Thm_FiniteEnergyPlane_exists_isCompatibleXiStructure_piXi_ds_eq
import Theorems.hex_a5.hex_86.Thm_FiniteEnergyPlane_hasLoopWind_comp_ccwLoop_sub_of_injOn
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.hex_a7.hex_11.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! Sketch of the Bishop-disk child of Hryniewicz (2014) Lemma 3.5: the explicit radial disk over
the chart `φ`, with the compatible structure, the `(a, w)`-equations, the energy and the winding
taken from four published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_embeddedHoloDisk_of_charField_eq_smul_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (φ : ℂ → ℂ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (hφi : Set.InjOn φ (ball 0 r)) (hφm : Set.MapsTo φ (ball 0 r) (ball 0 1))
    (hφd : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ))
    (hchar : ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e (φ ζ)) ζ = (c : ℂ) * ζ) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e (φ 0) (ball 0 1) u₀ ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∈ e '' ball 0 1 := by
  obtain ⟨heC, hρ, heS, heI, heD⟩ := he
  -- the radial disk
  set τ : ℝ := r / 2 with hτdef
  have hτ : 0 < τ := by positivity
  set f : ℂ → V 1 := fun ζ => e (φ ζ) with hfdef
  have hfC : ContDiff ℝ ∞ f := heC.comp hφ
  set w : ℂ → V 1 := fun ζ => f (τ • ζ) with hwdef
  have hwC : ContDiff ℝ ∞ w := hfC.comp (contDiff_const_smul τ)
  set K : ℝ := c * τ ^ 2 with hKdef
  have hK : 0 < K := by positivity
  set g : ℂ → ℝ := fun ζ => K * (‖ζ‖ ^ 2 - 1) with hgdef
  set u : ℂ → V 1 := fun ζ => Real.exp (g ζ) • w ζ with hudef
  have hgC : ContDiff ℝ ∞ g := contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  have huC : ContDiff ℝ ∞ u := hgC.exp.smul hwC
  -- elementary facts
  have hball : ∀ ζ ∈ ball (0 : ℂ) 2, τ • ζ ∈ ball (0 : ℂ) r := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have : r = τ * 2 := by rw [hτdef]; ring
    rw [this]; exact mul_lt_mul_of_pos_left hζ hτ
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ ball (0 : ℂ) 2 := fun z hz =>
    closedBall_subset_ball (by norm_num) hz
  have h1ρ : ball (0 : ℂ) 1 ⊆ ball 0 ρ := ball_subset_ball hρ.le
  have hwS : Set.MapsTo w (ball 0 2) (energySurface H) := fun ζ hζ =>
    heS (h1ρ (hφm (hball ζ hζ)))
  have hwe : ∀ ζ ∈ ball (0 : ℂ) 2, w ζ ∈ e '' ball 0 1 := fun ζ hζ =>
    ⟨φ (τ • ζ), hφm (hball ζ hζ), rfl⟩
  have hwI : Set.InjOn w (ball 0 2) := by
    intro ζ hζ ζ' hζ' h
    have h1 := heI (h1ρ (hφm (hball ζ hζ))) (h1ρ (hφm (hball ζ' hζ'))) h
    have h2 := hφi (hball ζ hζ) (hball ζ' hζ') h1
    exact smul_right_injective ℂ hτ.ne' h2
  have hS0 : ∀ x ∈ energySurface H, x ≠ 0 := by
    rintro x hx rfl
    have := hH.2.2 0 hx
    simp at this
  have hprojw : ∀ ζ ∈ ball (0 : ℂ) 2, proj H (u ζ) = w ζ := fun ζ hζ =>
    proj_smul_eq_of_mem_energySurface H hH (w ζ) (hwS hζ) _ (Real.exp_pos _)
  -- derivatives
  have hdw : ∀ ζ v, fderiv ℝ w ζ v = τ • fderiv ℝ f (τ • ζ) v := by
    intro ζ v
    have h1 : HasFDerivAt (fun ζ : ℂ => τ • ζ) (τ • ContinuousLinearMap.id ℝ ℂ) ζ :=
      (hasFDerivAt_id ζ).const_smul τ
    have h2 := ((hfC.differentiable (by simp)) (τ • ζ)).hasFDerivAt.comp ζ h1
    rw [show w = f ∘ (fun ζ : ℂ => τ • ζ) from rfl, h2.fderiv]
    simp
  have hcf : ∀ ζ ∈ ball (0 : ℂ) r, liouville (f ζ) (dt f ζ) = c * ζ.re ∧
      liouville (f ζ) (ds f ζ) = -(c * ζ.im) := by
    intro ζ hζ
    have h := hchar ζ hζ
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [charField, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 h2
    exact ⟨h1, by linarith⟩
  have hlsmul : ∀ (x v : V 1) (t : ℝ), liouville x (t • v) = t * liouville x v := by
    intro x v t
    simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hls : ∀ z ∈ ball (0 : ℂ) 2, liouville (w z) (ds w z) = -(K * z.im) := by
    intro z hz
    have := (hcf _ (hball z hz)).2
    simp only [ds] at this ⊢
    rw [hdw, hlsmul]
    change τ * liouville (f (τ • z)) (fderiv ℝ f (τ • z) 1) = _
    rw [this, Complex.smul_im, hKdef]
    ring
  have hlt : ∀ z ∈ ball (0 : ℂ) 2, liouville (w z) (dt w z) = K * z.re := by
    intro z hz
    have := (hcf _ (hball z hz)).1
    simp only [dt] at this ⊢
    rw [hdw, hlsmul]
    change τ * liouville (f (τ • z)) (fderiv ℝ f (τ • z) Complex.I) = _
    rw [this, Complex.smul_re, hKdef]
    ring
  have homsmul : ∀ (x v : V 1) (s t : ℝ), omega0 (s • x) (t • v) = s * t * omega0 x v := by
    intro x v s t
    have hj : j0 (s • x) = s • j0 x := by
      funext k
      simp only [j0, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [omega0, dot, hj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpos : ∀ z ∈ ball (0 : ℂ) 2, 0 < omega0 (ds w z) (dt w z) := by
    intro z hz
    have hξ := hball z hz
    have hev : charField f =ᶠ[𝓝 (τ • z)] fun ζ => (c : ℂ) * ζ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hξ) fun ζ hζ => hchar ζ hζ
    have hdiv := charField_div_eq_omega0 f hfC (τ • z)
    have hcd : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ)
        (τ • z) := (hasFDerivAt_id _).const_mul _
    rw [hev.fderiv_eq, hcd.fderiv] at hdiv
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, add_zero, mul_zero] at hdiv
    show 0 < omega0 (fderiv ℝ w z 1) (fderiv ℝ w z Complex.I)
    rw [hdw, hdw, homsmul]
    change 0 < τ * τ * omega0 (ds f (τ • z)) (dt f (τ • z))
    rw [← hdiv]
    positivity
  have hwD : ∀ z ∈ ball (0 : ℂ) 2, Function.Injective (fderiv ℝ w z) := by
    intro z hz v v' hvv
    have hξ := hball z hz
    have hfd : ∀ q, fderiv ℝ f (τ • z) q = fderiv ℝ e (φ (τ • z)) (fderiv ℝ φ (τ • z) q) := by
      intro q
      rw [show f = e ∘ φ from rfl, fderiv_comp _ ((heC.differentiable (by simp)) _)
        ((hφ.differentiable (by simp)) _)]
      rfl
    have hφu : Function.Injective (fderiv ℝ φ (τ • z) : ℂ →ₗ[ℝ] ℂ) :=
      ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
        (hφd _ hξ).ne'.isUnit)).1
    rw [hdw, hdw, hfd, hfd] at hvv
    have h1 := smul_right_injective (V 1) hτ.ne' hvv
    exact hφu (heD _ (h1ρ (hφm hξ)) h1)
  -- the compatible structure
  obtain ⟨J₀, hJ₀, hJw⟩ :=
    exists_isCompatibleXiStructure_piXi_ds_eq H hH w 2 one_lt_two hwC hwS hwI hpos
  refine ⟨J₀, hJ₀, u, ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact huC.contDiffOn
  · intro z hz
    exact smul_ne_zero (Real.exp_pos _).ne' (hS0 _ (hwS (hcl z hz.1)))
  · -- holomorphic
    intro z hz
    have hz2 : z ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hz.1
    refine ⟨huC.differentiable (by simp) z, ?_⟩
    have hga := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).const_mul (K / 2)
    have hfun : (fun ζ => Real.exp (2 * (K / 2 * (‖ζ‖ ^ 2 - 1))) • w ζ) = u := by
      funext ζ
      simp only [hudef]
      congr 2
      ring
    have := dbarJ_exp_smul_eq_zero_of_liouville H hH J₀ hJ₀ (fun ζ => K / 2 * (‖ζ‖ ^ 2 - 1)) w z
      hga.differentiableAt ((hwC.differentiable (by simp)) z)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz2) fun ζ hζ => hwS hζ)
      (by rw [hlt z hz2]; simp only [ds, hga.fderiv]; simp [Complex.inner]; ring)
      (by rw [hls z hz2]; simp only [dt, hga.fderiv]; simp [Complex.inner]; ring)
      (hJw z (ball_subset_closedBall hz.1))
    rwa [hfun] at this
  · -- energy
    have := energy_exp_smul_lt_top_of_liouville_eq H hH w 2 K one_lt_two hK (hwC.of_le (by simp)).contDiffOn hwS
      hls hlt
    simpa using this
  · -- boundary
    have hnorm : ∀ (R : ℝ) (t : ℝ), ‖ccwLoop R t‖ = |R| := by
      intro R t
      simp [ccwLoop, Complex.norm_exp]
    refine ⟨fun t => φ (ccwLoop τ t), fun t => ⟨?_, ?_⟩, ?_⟩
    · apply hφm
      rw [mem_ball_zero_iff, hnorm, abs_of_pos hτ, hτdef]
      linarith
    · have h1 : ‖ccwLoop 1 t‖ = 1 := by rw [hnorm]; simp
      have h2 : τ • ccwLoop 1 t = ccwLoop τ t := by
        simp [ccwLoop, Complex.real_smul]
      simp only [hudef, hgdef, hwdef, hfdef, h1, h2]
      simp
    · exact hasLoopWind_comp_ccwLoop_sub_of_injOn φ r (hφ.of_le (by simp)) hφi
        (hφd 0 (mem_ball_self hr)) τ hτ (by rw [hτdef]; linarith)
  · -- injective
    intro z hz z' hz' h
    have hz2 := hcl z hz.1
    have hz2' := hcl z' hz'.1
    apply hwI hz2 hz2'
    rw [← hprojw z hz2, ← hprojw z' hz2', h]
  · -- injective derivative
    intro z hz
    have hz2 := hcl z hz.1
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) z hz.1)
      (huC.differentiable (by simp) z)]
    have hgd : HasFDerivAt g (fderiv ℝ g z) z := (hgC.differentiable (by simp) z).hasFDerivAt
    have hwd : HasFDerivAt w (fderiv ℝ w z) z := (hwC.differentiable (by simp) z).hasFDerivAt
    have hd : HasFDerivAt u _ z := (HasFDerivAt.exp hgd).smul hwd
    rw [hd.fderiv]
    have hHd : DifferentiableAt ℝ H (w z) := hH.1.differentiable (by simp) _
    have hH0 : ∀ v, fderiv ℝ H (w z) (fderiv ℝ w z v) = 0 := by
      intro v
      have hev : (fun ζ => H (w ζ)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz2) fun ζ hζ => hwS hζ
      have h : fderiv ℝ (fun ζ => H (w ζ)) z = fderiv ℝ (fun _ : ℂ => (1 : ℝ)) z :=
        hev.fderiv_eq
      rw [fderiv_const_apply, show (fun ζ => H (w ζ)) = H ∘ w from rfl,
        fderiv_comp z hHd hwd.differentiableAt] at h
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
      simpa using this
    have hpos' := hH.2.2 (w z) (hwS hz2)
    rw [injective_iff_map_eq_zero]
    intro v hv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply] at hv
    have hv2 := congrArg (fderiv ℝ H (w z)) hv
    rw [map_add, map_smul, map_smul, hH0, map_zero, smul_zero, zero_add, smul_eq_mul] at hv2
    have hgv : Real.exp (g z) • fderiv ℝ g z v = 0 := by
      rcases mul_eq_zero.mp hv2 with h | h
      · simpa using h
      · exact absurd h hpos'.ne'
    rw [hgv, zero_smul, add_zero] at hv
    have hwv := (smul_eq_zero.mp hv).resolve_left (Real.exp_pos _).ne'
    exact hwD z hz2 (by rw [hwv, map_zero])
  · intro z hz
    rw [hprojw z (hcl z hz)]
    exact hwe z (hcl z hz)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (φ : ℂ → ℂ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (hφi : Set.InjOn φ (ball 0 r)) (hφm : Set.MapsTo φ (ball 0 r) (ball 0 1))
    (hφd : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ))
    (hchar : ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e (φ ζ)) ζ = (c : ℂ) * ζ) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e (φ 0) (ball 0 1) u₀ ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∈ e '' ball 0 1 :=
  exists_embeddedHoloDisk_of_charField_eq_smul_aux H hH e ρ he φ c r hc hr hφ hφi hφm hφd hchar
