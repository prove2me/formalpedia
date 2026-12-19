-- Prove2me | solution 1 for FiniteEnergyPlane.cylJet2_mem_cylW2p_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:19:38.999962+00:00
-- url     : https://prove2.me/submissions/a02f77c3-5a73-44a4-8af4-ed20adbe48c3

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_f2.hex_fa.Thm_FiniteEnergyPlane_exists_cutoff_cylWeight_iteratedFDeriv
import Theorems.hex_6c.hex_9f.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
import Theorems.hex_73.hex_f9.Thm_CauchyRiemannIndex_tendsto_eLpNorm_zero_of_dominated
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace CM

lemma continuous_w (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

lemma w_nonneg (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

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

/-- Dominated, eventually stationary sequences converge in `L⁴`. -/
lemma conv {X : Type} [NormedAddCommGroup X] (Γ₀ : Finset ℂ) (F : ℕ → ℂ → X) (G : ℂ → X) (b : ℂ → ℝ)
    (hG : MemLp G 4 (cylDiskMeasure Γ₀)) (hb : MemLp b 4 (cylDiskMeasure Γ₀))
    (hF : ∀ k, AEStronglyMeasurable (F k) (cylDiskMeasure Γ₀))
    (hle : ∀ k, ∀ᵐ z ∂(cylDiskMeasure Γ₀), ‖F k z‖ ≤ b z)
    (hev : ∀ᵐ z ∂(cylDiskMeasure Γ₀), ∀ᶠ k in atTop, F k z = G z) :
    Tendsto (fun k => cylLpOrZero Γ₀ (F k)) atTop (𝓝 (cylLpOrZero Γ₀ G)) := by
  have hm : ∀ k, MemLp (F k) 4 (cylDiskMeasure Γ₀) := fun k => by
    refine hb.of_le (hF k) ?_
    filter_upwards [hle k] with z hz using hz.trans (le_abs_self _)
  have e1 : (fun k => cylLpOrZero Γ₀ (F k)) = fun k => (hm k).toLp (F k) := by
    funext k; unfold cylLpOrZero; rw [dif_pos (hm k)]
  have e2 : cylLpOrZero Γ₀ G = hG.toLp G := by unfold cylLpOrZero; rw [dif_pos hG]
  rw [e1, e2]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ G hG).2 ?_
  have he : ∀ k, eLpNorm (⇑((hm k).toLp (F k)) - G) 4 (cylDiskMeasure Γ₀) =
      eLpNorm (F k - G) 4 (cylDiskMeasure Γ₀) := fun k =>
    eLpNorm_congr_ae ((hm k).coeFn_toLp.sub EventuallyEq.rfl)
  simp_rw [he]
  refine CauchyRiemannIndex.tendsto_eLpNorm_zero_of_dominated (by norm_num) (by norm_num)
    (bound := fun z => b z + ‖G z‖) (MemLp.add (ε := ℝ) hb hG.norm)
    (fun k => (hF k).sub hG.1) (fun k => ?_) ?_
  · filter_upwards [hle k] with z hz
    simp only [Pi.sub_apply]
    linarith [norm_sub_le (F k z) (G z)]
  · filter_upwards [hev] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with k hk
    simp [hk]

end CM

open CM in
theorem cylJet2_mem_cylW2p_of_memLp_aux (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hreal : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀)) :
    cylJet2 Γ₀ v ∈ cylW2p Γ₀ := by
  obtain ⟨χ, hχs, hχ01, hχ0, hχ1, hχD⟩ := exists_cutoff_cylWeight_iteratedFDeriv Γ₀
  choose C hC using hχD
  let ψ : ContDiffBump (0 : ℂ) := ⟨1, (1 + R) / 2, one_pos, by linarith⟩
  have hWo : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hDo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hDW : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left (ball_subset_ball hR.le)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ → ℂ, f = fun k z => (ψ z * χ k z) • v z := ⟨_, rfl⟩
  have hfs : ∀ k, ContDiff ℝ ∞ (f k) := by
    intro k
    rw [hf]
    refine contDiff_smul_of_tsupport_subset hWo (ψ.contDiff.mul (hχs k)) ?_ hv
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
  have hftest : ∀ k, f k ∈ cylTestSections Γ₀ := by
    intro k
    obtain ⟨r, hr, hr0⟩ := hχ0 k
    refine ⟨⟨hfs k, r, hr, fun z hz => ?_⟩, fun t => ?_⟩
    · simp [hf, hr0 z hz]
    · rw [hf]; simp only
      rw [Complex.smul_im, hreal t, smul_zero]
  have hψ1 : ∀ z ∈ ball (0 : ℂ) 1, (fun y => ψ y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := fun z hz =>
    ψ.eventuallyEq_one_of_mem_ball (by simpa using hz)
  have hloc : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, f k =ᶠ[𝓝 z] fun y => χ k y • v y := by
    intro k z hz
    filter_upwards [hψ1 z hz] with y hy
    simp [hf, hy]
  have hev : ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) → ∀ᶠ k in atTop, f k =ᶠ[𝓝 z] v := by
    intro z hz hzΓ
    filter_upwards [hχ1 z (by simpa using hzΓ)] with k hk
    filter_upwards [hk, hloc k z hz] with y hy1 hy2
    simp [hy2, hy1]
  -- pointwise Leibniz bound
  have hC0 : ∀ n, 0 ≤ C n := fun n =>
    (mul_nonneg (pow_nonneg (w_nonneg Γ₀ 0) n) (norm_nonneg _)).trans (hC n 0 0 (by simp))
  have hL : ∀ m : ℕ, ∀ k, ∀ z ∈ ball (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) →
      cylWeight Γ₀ z ^ m * ‖iteratedFDeriv ℝ m (f k) z‖ ≤ ∑ i ∈ Finset.range (m + 1),
        (m.choose i * C i) * (cylWeight Γ₀ z ^ (m - i) * ‖iteratedFDeriv ℝ (m - i) v z‖) := by
    intro m k z hz hzΓ
    have hzD : z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hz, hzΓ⟩
    have hw := w_nonneg Γ₀ z
    have h := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (N := (m : ℕ∞ω)) (n := m)
      ((hχs k).contDiffOn.of_le (by exact_mod_cast le_top)) ((hv.mono hDW).of_le (by exact_mod_cast le_top))
      hDo.uniqueDiffOn hzD le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ hDo hzD] at h
    rw [((hloc k z hz).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hw m)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
    have hci := hC i k z hz
    calc cylWeight Γ₀ z ^ m * (m.choose i * ‖iteratedFDeriv ℝ i (χ k) z‖ * ‖iteratedFDeriv ℝ (m - i) v z‖)
        = m.choose i * (cylWeight Γ₀ z ^ i * ‖iteratedFDeriv ℝ i (χ k) z‖) *
            (cylWeight Γ₀ z ^ (m - i) * ‖iteratedFDeriv ℝ (m - i) v z‖) := by
          rw [show cylWeight Γ₀ z ^ m = cylWeight Γ₀ z ^ i * cylWeight Γ₀ z ^ (m - i) by
            rw [← pow_add]; congr 1; omega]; ring
      _ ≤ m.choose i * C i * (cylWeight Γ₀ z ^ (m - i) * ‖iteratedFDeriv ℝ (m - i) v z‖) := by
          gcongr
  -- the dominating functions
  have g0 := h0.norm
  have g1 := h1.norm
  have g2 := h2.norm
  have hjm : ∀ m k, Continuous fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ m (f k) z := fun m k =>
    ((continuous_w Γ₀).pow m).smul ((hfs k).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have T0 : Tendsto (fun k => cylLpOrZero Γ₀ (f k)) atTop (𝓝 (cylLpOrZero Γ₀ v)) := by
    refine conv Γ₀ _ _ (fun z => C 0 * ‖v z‖) h0 (g0.const_mul _)
      (fun k => (hfs k).continuous.aestronglyMeasurable) (fun k => ?_) ?_
    · filter_upwards [ae_good Γ₀] with z hz
      simpa using hL 0 k z hz.1 hz.2
    · filter_upwards [ae_good Γ₀] with z hz
      filter_upwards [hev z hz.1 hz.2] with k hk using hk.eq_of_nhds
  have T1 : Tendsto (fun k => cylLpOrZero Γ₀ fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (f k) z) atTop
      (𝓝 (cylLpOrZero Γ₀ fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)) := by
    refine conv Γ₀ _ _ (fun z => C 0 * ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ + C 1 * ‖v z‖) h1
      (MemLp.add (ε := ℝ) (g1.const_mul _) (g0.const_mul _))
      (fun k => by simpa using (hjm 1 k).aestronglyMeasurable) (fun k => ?_) ?_
    · filter_upwards [ae_good Γ₀] with z hz
      have h := hL 1 k z hz.1 hz.2
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (w_nonneg Γ₀ z)]
      simpa [Finset.sum_range_succ] using h
    · filter_upwards [ae_good Γ₀] with z hz
      filter_upwards [hev z hz.1 hz.2] with k hk
      rw [(hk.iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds]
  have T2 : Tendsto (fun k => cylLpOrZero Γ₀ fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 (f k) z)
      atTop (𝓝 (cylLpOrZero Γ₀ fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)) := by
    refine conv Γ₀ _ _ (fun z => C 0 * ‖cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z‖ +
        2 * C 1 * ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ + C 2 * ‖v z‖) h2
      (MemLp.add (ε := ℝ) (MemLp.add (ε := ℝ) (g2.const_mul _) (g1.const_mul _)) (g0.const_mul _))
      (fun k => (hjm 2 k).aestronglyMeasurable) (fun k => ?_) ?_
    · filter_upwards [ae_good Γ₀] with z hz
      have h := hL 2 k z hz.1 hz.2
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (w_nonneg Γ₀ z),
        Real.norm_of_nonneg (pow_nonneg (w_nonneg Γ₀ z) 2)]
      simpa [Finset.sum_range_succ] using h
    · filter_upwards [ae_good Γ₀] with z hz
      filter_upwards [hev z hz.1 hz.2] with k hk
      rw [(hk.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (T0.prodMk_nhds (T1.prodMk_nhds T2))
    (Eventually.of_forall fun k => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f k, hftest k, rfl⟩))

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem solution (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hreal : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀)) :
    cylJet2 Γ₀ v ∈ cylW2p Γ₀ :=
  cylJet2_mem_cylW2p_of_memLp_aux Γ₀ v R hR hv hreal h0 h1 h2
