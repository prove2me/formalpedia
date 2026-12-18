-- Prove2me | solution 1 for FiniteEnergyPlane.cylJet1_mem_cylW1p_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:31:46.889318+00:00
-- url     : https://prove2.me/submissions/6ccff932-6a8a-4e8d-b03d-dae3291b0075

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_b7.hex_09.Thm_FiniteEnergyPlane_exists_cutoff_cylWeight
import Theorems.hex_6c.hex_9f.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
import Theorems.hex_73.hex_f9.Thm_CauchyRiemannIndex_tendsto_eLpNorm_zero_of_dominated
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.Complete



/-!
# TS leaf W 7fb829b1: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace WG

lemma it1 (h : ℂ → ℂ) (z : ℂ) :
    iteratedFDeriv ℝ 1 h z = (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm (fderiv ℝ h z) := by
  ext m
  simp [iteratedFDeriv_one_apply]

lemma norm_it1 (h : ℂ → ℂ) (z : ℂ) : ‖iteratedFDeriv ℝ 1 h z‖ = ‖fderiv ℝ h z‖ := by
  rw [it1, LinearIsometryEquiv.norm_map]

lemma continuous_cylWeight' (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

lemma cylWeight_nonneg' (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

/-- Almost every point of `cylDiskMeasure Γ₀` is in the open unit disk and off `Γ₀`. -/
lemma ae_good (Γ₀ : Finset ℂ) :
    ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 ∧ z ∉ (Γ₀ : Set ℂ) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_mem measurableSet_ball
  have h2 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using Γ₀.finite_toSet.measure_zero volume
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩

end WG

open WG in
theorem cylJet1_mem_cylW1p_of_memLp_aux (Γ₀ : Finset ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (h0 : MemLp g 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀)) :
    cylJet1 Γ₀ g ∈ cylW1p Γ₀ := by
  obtain ⟨χ, C, hχs, hχ01, hχ0, hχ1, hχD⟩ := exists_cutoff_cylWeight Γ₀
  let ψ : ContDiffBump (0 : ℂ) := ⟨1, (1 + R) / 2, one_pos, by linarith⟩
  have hWo : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  -- the approximants
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ → ℂ, f = fun k z => (ψ z * χ k z) • g z := ⟨_, rfl⟩
  have hfs : ∀ k, ContDiff ℝ ∞ (f k) := by
    intro k
    rw [hf]
    refine contDiff_smul_of_tsupport_subset hWo (ψ.contDiff.mul (hχs k)) ?_ hg
    intro z hz
    refine ⟨?_, fun hzΓ => ?_⟩
    · have := (tsupport_mul_subset_left (f := fun z => ψ z) (g := χ k)) hz
      rw [ψ.tsupport_eq] at this
      exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 this) (by
        show (1 + R) / 2 < R; linarith))
    · obtain ⟨r, hr, hr0⟩ := hχ0 k
      have hz' := (tsupport_mul_subset_right (f := fun z => ψ z) (g := χ k)) hz
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz'
      filter_upwards [ball_mem_nhds z hr] with y hy
      exact hr0 y ⟨z, hzΓ, by rw [mem_ball, dist_eq_norm] at hy; exact hy⟩
  have hftest : ∀ k, f k ∈ cylTestMaps Γ₀ := by
    intro k
    obtain ⟨r, hr, hr0⟩ := hχ0 k
    refine ⟨hfs k, r, hr, fun z hz => ?_⟩
    simp [hf, hr0 z hz]
  have hC : 0 ≤ C :=
    (mul_nonneg (cylWeight_nonneg' Γ₀ 0) (norm_nonneg _)).trans (hχD 0 0 (by simp))
  have hψ1 : ∀ z ∈ ball (0 : ℂ) 1, (fun y => ψ y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := fun z hz =>
    ψ.eventuallyEq_one_of_mem_ball (by simpa using hz)
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) → DifferentiableAt ℝ g z := fun z hz hzΓ =>
    (hg.contDiffAt (hWo.mem_nhds ⟨by
      rw [mem_ball_zero_iff] at hz ⊢; linarith, hzΓ⟩)).differentiableAt (by simp)
  -- the derivative of the approximants on the punctured disk
  have hDf : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) →
      fderiv ℝ (f k) z = χ k z • fderiv ℝ g z + (fderiv ℝ (χ k) z).smulRight (g z) := by
    intro k z hz hzΓ
    have hloc : f k =ᶠ[𝓝 z] (χ k • g) := by
      filter_upwards [hψ1 z hz] with y hy
      simp [hf, hy]
    rw [hloc.fderiv_eq, fderiv_smul (((hχs k).differentiable (by simp)) z) (hgd z hz hzΓ)]
  -- eventually the approximants agree with `g` near each point of the punctured disk
  have hev : ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) → ∀ᶠ k in atTop, f k =ᶠ[𝓝 z] g := by
    intro z hz hzΓ
    filter_upwards [hχ1 z (by simpa using hzΓ)] with k hk
    filter_upwards [hk, hψ1 z hz] with y hy1 hy2
    simp [hf, hy1, hy2]
  -- pointwise bounds
  have hb0 : ∀ k z, ‖f k z‖ ≤ ‖g z‖ := by
    intro k z
    rw [hf]
    simp only
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_le]
    have := hχ01 k z
    have := ψ.nonneg (x := z)
    have := ψ.le_one (x := z)
    constructor <;> nlinarith
  have hb1 : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) →
      ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z‖ ≤
        ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z‖ + C * ‖g z‖ := by
    intro k z hz hzΓ
    have hw := cylWeight_nonneg' Γ₀ z
    rw [norm_smul, norm_smul, norm_it1, norm_it1, hDf k z hz hzΓ, Real.norm_of_nonneg hw]
    have h01 := hχ01 k z
    calc cylWeight Γ₀ z * ‖χ k z • fderiv ℝ g z + (fderiv ℝ (χ k) z).smulRight (g z)‖
        ≤ cylWeight Γ₀ z * (‖fderiv ℝ g z‖ + ‖fderiv ℝ (χ k) z‖ * ‖g z‖) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg h01.1]
            exact mul_le_of_le_one_left (norm_nonneg _) h01.2
          · rw [ContinuousLinearMap.norm_smulRight_apply]
      _ = cylWeight Γ₀ z * ‖fderiv ℝ g z‖ +
            (cylWeight Γ₀ z * ‖fderiv ℝ (χ k) z‖) * ‖g z‖ := by ring
      _ ≤ cylWeight Γ₀ z * ‖fderiv ℝ g z‖ + C * ‖g z‖ := by
          gcongr
          exact hχD k z hz
  -- measurability and `L⁴` membership of the approximant jets
  have hF0m : ∀ k, AEStronglyMeasurable (f k) (cylDiskMeasure Γ₀) := fun k =>
    (hfs k).continuous.aestronglyMeasurable
  have hF1c : ∀ k, Continuous fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z := fun k =>
    (continuous_cylWeight' Γ₀).smul
      ((hfs k).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
  have hF0 : ∀ k, MemLp (f k) 4 (cylDiskMeasure Γ₀) := fun k =>
    h0.of_le (hF0m k) (ae_of_all _ (hb0 k))
  have hB : MemLp (fun z => ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z‖ + C * ‖g z‖) 4
      (cylDiskMeasure Γ₀) := h1.norm.add (h0.norm.const_mul C)
  have hF1 : ∀ k, MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z) 4
      (cylDiskMeasure Γ₀) := by
    intro k
    refine hB.of_le (hF1c k).aestronglyMeasurable ?_
    filter_upwards [ae_good Γ₀] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb1 k z hz.1 hz.2
  -- convergence of the two components
  have T0 : Tendsto (fun k => (hF0 k).toLp (f k)) atTop (𝓝 (h0.toLp g)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g h0).2 ?_
    have he : ∀ k, eLpNorm (⇑((hF0 k).toLp (f k)) - g) 4 (cylDiskMeasure Γ₀) =
        eLpNorm (f k - g) 4 (cylDiskMeasure Γ₀) := fun k =>
      eLpNorm_congr_ae ((hF0 k).coeFn_toLp.sub EventuallyEq.rfl)
    simp_rw [he]
    refine CauchyRiemannIndex.tendsto_eLpNorm_zero_of_dominated (by norm_num) (by norm_num)
      (bound := fun z => 2 * ‖g z‖) (h0.norm.const_mul 2)
      (fun k => (hF0m k).sub h0.1) (fun k => ae_of_all _ fun z => ?_) ?_
    · simp only [Pi.sub_apply]
      have := hb0 k z
      linarith [norm_sub_le (f k z) (g z)]
    · filter_upwards [ae_good Γ₀] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz.1 hz.2] with k hk
      simp [hk.eq_of_nhds]
  have T1 : Tendsto (fun k => (hF1 k).toLp _) atTop (𝓝 (h1.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ h1).2 ?_
    have he : ∀ k, eLpNorm (⇑((hF1 k).toLp _) -
          fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀) =
        eLpNorm ((fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z) -
          fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀) := fun k =>
      eLpNorm_congr_ae ((hF1 k).coeFn_toLp.sub EventuallyEq.rfl)
    simp_rw [he]
    refine CauchyRiemannIndex.tendsto_eLpNorm_zero_of_dominated (by norm_num) (by norm_num)
      (bound := fun z => 2 * ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z‖ + C * ‖g z‖)
      ((h1.norm.const_mul 2).add (h0.norm.const_mul C))
      (fun k => (hF1c k).aestronglyMeasurable.sub h1.1) (fun k => ?_) ?_
    · filter_upwards [ae_good Γ₀] with z hz
      simp only [Pi.sub_apply]
      have := hb1 k z hz.1 hz.2
      linarith [norm_sub_le (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z)
        (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z)]
    · filter_upwards [ae_good Γ₀] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz.1 hz.2] with k hk
      simp [it1, hk.fderiv_eq]
  have hjet : ∀ k, cylJet1 Γ₀ (f k) = ((hF0 k).toLp _, (hF1 k).toLp _) := fun k => by
    unfold cylJet1 cylLpOrZero
    rw [dif_pos (hF0 k), dif_pos (hF1 k)]
  have hjetg : cylJet1 Γ₀ g = (h0.toLp _, h1.toLp _) := by
    unfold cylJet1 cylLpOrZero
    rw [dif_pos h0, dif_pos h1]
  have hT : Tendsto (fun k => cylJet1 Γ₀ (f k)) atTop (𝓝 (cylJet1 Γ₀ g)) := by
    rw [hjetg]
    simp_rw [hjet]
    exact T0.prodMk_nhds T1
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hT
    (Eventually.of_forall fun k => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f k, hftest k, rfl⟩))

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

theorem solution (Γ₀ : Finset ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (h0 : MemLp g 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀)) :
    cylJet1 Γ₀ g ∈ cylW1p Γ₀ :=
  FiniteEnergyPlane.cylJet1_mem_cylW1p_of_memLp_aux Γ₀ g R hR hg h0 h1
