-- Prove2me | solution 1 for DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:46:15.878533+00:00
-- url     : https://prove2.me/submissions/1f39a2c0-b95f-487a-9e2c-3250da28ac35

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Theorems.hex_d6.hex_d4.Thm_DeGiorgi_exists_smooth_W1p_approx_of_supportedWitness
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma exists_smooth_cutoff
    {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ η : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, hη_range, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have hx_closure : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, hη_support] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) hx_closure)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (hη_one_iff x).1 hx
  · rw [tsupport, hη_support]
    exact Metric.closure_thickening_subset_cthickening δ K |>.trans hδΩ
private lemma memW01p_of_global_approx_supported
    {Ω : Set E} {p : ℝ≥0∞} {u : E → ℝ}
    (hw : MemW1pWitness p u Ω)
    (φ : ℕ → E → ℝ)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφ_compact : ∀ n, HasCompactSupport (φ n))
    (hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω)
    (hφ_fun :
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict Ω))
        atTop (nhds 0))
    (hφ_grad :
      ∀ i : Fin d, Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (volume.restrict Ω)) atTop (nhds 0)) :
    MemW01p p u Ω := by
  let _ := (inferInstance : NeZero d)
  exact ⟨hw.memW1p, hw, φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
omit [NeZero d] in
private theorem tsupport_mul_smooth_bounded_p_weakGrad_component_subset
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : MemW1pWitness p u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (i : Fin d) :
    tsupport
        (fun x =>
          (MemW1pWitness.mul_smooth_bounded_p
            (d := d) (p := p) hp hΩ hw hη hC₀ hC₁ hη_bound hη_grad_bound).weakGrad x i) ⊆
      tsupport η := by
  have hfirst :
      tsupport (fun x => η x * hw.weakGrad x i) ⊆ tsupport η :=
    tsupport_mul_subset_left
  have hsecond :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆ tsupport η :=
    (tsupport_mul_subset_left :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆
        tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1))).trans <|
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans subset_rfl
  simpa [MemW1pWitness.mul_smooth_bounded_p, PiLp.toLp_apply, smul_eq_mul] using
    (tsupport_add
      (fun x => η x * hw.weakGrad x i)
      (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)).trans
      (union_subset hfirst hsecond)
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    MemW01p (ENNReal.ofReal p) u Ω := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal (le_of_lt hp) : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  rcases hu with ⟨hu_memLp, hu_grad⟩
  choose g hg_memLp hg_weak using hu_grad
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  let hw : MemW1pWitness (ENNReal.ofReal p) u Ω :=
    { memLp := hu_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hu_compact.isCompact.exists_cthickening_subset_open hΩ hu_sub
  let K : Set E := Metric.cthickening δ (tsupport u)
  have hK_compact : IsCompact K := hu_compact.isCompact.cthickening (r := δ)
  have hKΩ : K ⊆ Ω := hδΩ
  obtain ⟨η, hη_smooth, hη_compact, hη_range, hη_one, hη_sub⟩ :=
    exists_smooth_cutoff (d := d) hK_compact hΩ hKΩ
  have hη_bound : ∀ x, |η x| ≤ 1 := by
    intro x
    rcases hη_range ⟨x, rfl⟩ with ⟨hx0, hx1⟩
    rw [abs_of_nonneg hx0]
    exact hx1
  have hη_fderiv_compact : HasCompactSupport (fderiv ℝ η) := hη_compact.fderiv (𝕜 := ℝ)
  obtain ⟨Cη, hCη⟩ := hη_fderiv_compact.isCompact.exists_bound_of_continuousOn
    ((hη_smooth.continuous_fderiv (by simp)).continuousOn)
  let C₁ : ℝ := max Cη 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  have hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁ := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ η)
    · exact (hCη x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [C₁, hzero]
  let v : E → ℝ := fun x => η x * u x
  let hwCut :=
    MemW1pWitness.mul_smooth_bounded_p
      (d := d) (p := ENNReal.ofReal p) hp_enn hΩ hw hη_smooth
      zero_le_one hC₁_nonneg hη_bound hη_grad_bound
  have hv_eq_u : v = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · have hηx : η x = 1 := hη_one x (Metric.self_subset_cthickening (tsupport u) hx)
      simp [v, hηx]
    · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [v, hux]
  have hv_sub : tsupport v ⊆ tsupport η := tsupport_smul_subset_left η u
  have hgrad_sub :
      ∀ i : Fin d, tsupport (fun x => hwCut.weakGrad x i) ⊆ tsupport η := by
    intro i
    exact tsupport_mul_smooth_bounded_p_weakGrad_component_subset
      (d := d) (p := ENNReal.ofReal p) hp_enn hΩ hw hη_smooth zero_le_one hC₁_nonneg hη_bound
      hη_grad_bound i
  rcases exists_smooth_W1p_approx_of_supportedWitness
      (d := d) (Ω := Ω) (K := tsupport η) hΩ hp hwCut
      hη_compact.isCompact hη_sub hv_sub hgrad_sub with
    ⟨φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  simpa [v, hv_eq_u] using
    memW01p_of_global_approx_supported hwCut φ hφ_smooth hφ_compact hφ_sub hφ_fun hφ_grad
end DeGiorgi
