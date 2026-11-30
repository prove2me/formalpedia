-- Prove2me | solution 1 for GaussianSobolev.gradient_L2_convergence_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:46:24.899118+00:00
-- url     : https://prove2.me/submissions/d5a803ae-b0f7-4d95-94e3-d14d8ec9ae1e

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_fc.hex_47.Thm_GaussianSobolev_mollify_compact_support
import Theorems.hex_f4.hex_82.Thm_GaussianSobolev_mollify_tendsto_uniformly_on_compact
import Theorems.hex_53.hex_2e.Thm_GaussianSobolev_fderiv_mollify_eq_mollify_fderiv_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : Continuous (fun x => fderiv ℝ g x))
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_fderiv.mpr ⟨hg_diff, hg_grad_cont⟩
  have hg_compact : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      (fun x hx => hg_supp (subset_closure hx))
  set K := Metric.closedBall (0 : E n) (2 * R + Real.sqrt n + 1) with hK_def
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * R + Real.sqrt n + 1)
  have hμK_finite : stdGaussianE n K < ⊤ := by
    calc stdGaussianE n K ≤ stdGaussianE n Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have h_supp_in_K : ∀ ε, 0 < ε → ε < 1 → ∀ x, x ∉ K →
      fderiv ℝ (mollify ε g) x = 0 ∧ fderiv ℝ g x = 0 := by
    intro ε hε_pos hε_lt_1 x hx
    constructor
    · have h_mol_supp : tsupport (mollify ε g) ⊆ Metric.closedBall 0 (2 * R + ε * Real.sqrt n) :=
        mollify_compact_support hR hg_supp hε_pos
      have h_mol_in_K : tsupport (mollify ε g) ⊆ K := by
        apply subset_trans h_mol_supp
        apply Metric.closedBall_subset_closedBall
        have h1 : ε * Real.sqrt n ≤ Real.sqrt n := by
          calc ε * Real.sqrt n ≤ 1 * Real.sqrt n := by nlinarith [Real.sqrt_nonneg n, hε_lt_1]
            _ = Real.sqrt n := one_mul _
        linarith [Real.sqrt_nonneg n]
      have hx_not_supp : x ∉ tsupport (mollify ε g) := fun h => hx (h_mol_in_K h)
      have h_zero_nbhd : mollify ε g =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        use (tsupport (mollify ε g))ᶜ
        constructor
        · exact (isClosed_tsupport _).isOpen_compl.mem_nhds hx_not_supp
        · intro y hy
          exact (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      rw [h_zero_nbhd.fderiv_eq]
      exact fderiv_const_apply 0
    · have hx_not_in_2R : x ∉ Metric.closedBall 0 (2 * R) := by
        intro hx_in
        have hsqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
        have : x ∈ K := Metric.closedBall_subset_closedBall (by linarith) hx_in
        exact hx this
      have hx_not_supp : x ∉ tsupport g := fun h => hx_not_in_2R (hg_supp h)
      have h_zero_nbhd : g =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        use (tsupport g)ᶜ
        constructor
        · exact (isClosed_tsupport _).isOpen_compl.mem_nhds hx_not_supp
        · intro y hy
          exact (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      rw [h_zero_nbhd.fderiv_eq]
      exact fderiv_const_apply 0
  have h_unif_conv_on_K : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K,
      ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖ < δ := by
    intro δ hδ
    set S := Metric.sphere (0 : E n) 1 with hS_def
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have h_joint_cont : Continuous (fun p : E n × E n => fderiv ℝ g p.1 p.2) := by
      exact (hg_grad_cont.comp continuous_fst).clm_apply continuous_snd
    have h_fv_cont : ∀ v, Continuous (fun y => fderiv ℝ g y v) := by
      intro v
      have h : Continuous (fun y : E n => (y, v)) :=
        Continuous.prodMk continuous_id (continuous_const (y := v))
      exact h_joint_cont.comp h
    have h_fderiv_unif_cont : UniformContinuousOn (fun x => fderiv ℝ g x) K := by
      exact hK_compact.uniformContinuousOn_of_continuous hg_grad_cont.continuousOn
    by_cases hn : n = 0
    · use 1, one_pos
      intro ε _ _ x _
      subst hn
      have : (fderiv ℝ (mollify ε g) x - fderiv ℝ g x) = 0 := by
        ext v
        have hv : v = 0 := Subsingleton.elim v 0
        simp [hv]
      rw [this, norm_zero]
      exact hδ
    · push Not at hn
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      have h_fi_cont : ∀ i, Continuous (fun y => fderiv ℝ g y (b i)) := fun i => h_fv_cont (b i)
      set K' := K + Metric.closedBall (0 : E n) 1
      have hK'_compact : IsCompact K' := hK_compact.add (isCompact_closedBall 0 1)
      have hK_sub_K' : K ⊆ K' := by
        intro x hx
        rw [Set.mem_add]
        exact ⟨x, hx, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      have h_unif_i : ∀ i, TendstoUniformlyOn (fun ε => mollify ε (fun y => fderiv ℝ g y (b i)))
          (fun y => fderiv ℝ g y (b i)) (nhdsWithin 0 (Set.Ioi 0)) K' := by
        intro i
        exact mollify_tendsto_uniformly_on_compact hK'_compact (h_fi_cont i)

      have h_eps_i : ∀ i, ∀ δ' > 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x ∈ K',
          dist (fderiv ℝ g x (b i)) (mollify ε (fun y => fderiv ℝ g y (b i)) x) < δ' := by
        intro i δ' hδ'
        have h_i := h_unif_i i
        rw [Metric.tendstoUniformlyOn_iff] at h_i
        exact h_i δ' hδ'
      set δ' := δ / (Real.sqrt n + 1) with hδ'_def
      have hδ'_pos : δ' > 0 := div_pos hδ (by linarith [Real.sqrt_nonneg n])
      have h_finite_inter : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ i, ∀ x ∈ K', dist (fderiv ℝ g x (b i)) (mollify ε (fun y => fderiv ℝ g y (b i)) x) < δ' := by
        have := Filter.eventually_all.mpr (fun i => h_eps_i i δ' hδ'_pos)
        filter_upwards [this] with ε hε i x hx
        exact hε i x hx
      rw [eventually_nhdsWithin_iff] at h_finite_inter
      obtain ⟨U, hU_nhds, hU_cond⟩ := Filter.eventually_iff_exists_mem.mp h_finite_inter
      obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
      use ε₀, hε₀_pos
      intro ε hε_pos hε_lt_ε₀ x hx
      have hε_in_U : ε ∈ U := by
        apply hε₀_ball
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact hε_lt_ε₀
      have hε_in_Ioi : ε ∈ Set.Ioi (0 : ℝ) := hε_pos
      have h_bound_basis : ∀ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| < δ' := by
        intro i
        have := hU_cond ε hε_in_U hε_in_Ioi i x (hK_sub_K' hx)
        rwa [Real.dist_eq, abs_sub_comm] at this
      have h_commute : ∀ i, fderiv ℝ (mollify ε g) x (b i) = mollify ε (fun y => fderiv ℝ g y (b i)) x := by
        intro i
        exact fderiv_mollify_eq_mollify_fderiv_apply hε_pos hg_c1 hg_compact x (b i)
      have h_bound_sqrt : Real.sqrt n * δ' < δ := by
        have h2 : (Real.sqrt n + 1) * δ' = δ := by rw [hδ'_def]; field_simp
        nlinarith [Real.sqrt_nonneg n, hδ'_pos]

      apply lt_of_le_of_lt
      · apply ContinuousLinearMap.opNorm_le_of_unit_norm (C := Real.sqrt n * δ')
        · apply mul_nonneg (Real.sqrt_nonneg n) (le_of_lt hδ'_pos)
        · intro v hv_norm
          rw [Real.norm_eq_abs]
          have hv_expand : v = ∑ i, (b.repr v i) • (b i) := (b.sum_repr v).symm
          have h_diff_apply : (fderiv ℝ (mollify ε g) x - fderiv ℝ g x) v =
              ∑ i, (b.repr v i) * ((fderiv ℝ (mollify ε g) x - fderiv ℝ g x) (b i)) := by
            conv_lhs => rw [hv_expand]
            simp only [map_sum, map_smul, smul_eq_mul]
          rw [h_diff_apply]
          have h_basis_diff : ∀ i, (fderiv ℝ (mollify ε g) x - fderiv ℝ g x) (b i) =
              mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i) := by
            intro i
            simp only [sub_apply, h_commute i]
          simp_rw [h_basis_diff]
          have h1 : |∑ i : Fin n, b.repr v i *
                  (mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i))|
              ≤ ∑ i : Fin n, |b.repr v i| *
                  |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| := by
            calc |∑ i, b.repr v i * (mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i))|
                ≤ ∑ i, |b.repr v i * (mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i, |b.repr v i| * |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| := by
                  congr 1; ext i; exact abs_mul _ _
          have h2 : ∑ i : Fin n, |b.repr v i| *
                |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)|
              ≤ (∑ i, |b.repr v i| ^ 2).sqrt *
                (∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2).sqrt :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          have h_sum_eq_one : (∑ i : Fin n, |b.repr v i| ^ 2).sqrt = 1 := by
            have h_isometry : ‖b.repr v‖ = ‖v‖ := b.repr.norm_map v
            have h_norm_sq := EuclideanSpace.norm_sq_eq (b.repr v)
            have h_sum : (∑ i, |b.repr v i| ^ 2) = ‖b.repr v‖ ^ 2 := by
              rw [h_norm_sq]
              simp only [Real.norm_eq_abs, sq_abs]
            rw [h_sum, h_isometry, hv_norm, one_pow, Real.sqrt_one]
          have h_sum_bound : (∑ i : Fin n, |mollify ε (fun y => fderiv ℝ g y (b i)) x -
                fderiv ℝ g x (b i)| ^ 2).sqrt ≤ Real.sqrt n * δ' := by
            have h_le : ∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2
                ≤ n * δ' ^ 2 := by
              calc ∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2
                  ≤ ∑ _i : Fin n, δ' ^ 2 := by
                    apply Finset.sum_le_sum
                    intro i _
                    have h_abs_nonneg := abs_nonneg (mollify ε (fun y => fderiv ℝ g y (b i)) x -
                        fderiv ℝ g x (b i))
                    apply sq_le_sq' (by linarith) (le_of_lt (h_bound_basis i))
                _ = n * δ' ^ 2 := by rw [Finset.sum_const, Finset.card_fin]; simp [nsmul_eq_mul]
            calc (∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2).sqrt
                ≤ (n * δ' ^ 2).sqrt := Real.sqrt_le_sqrt h_le
              _ = Real.sqrt n * δ' := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hδ'_pos)]

          calc |∑ i, b.repr v i * (mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i))|
              ≤ ∑ i, |b.repr v i| * |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| := h1
            _ ≤ (∑ i, |b.repr v i| ^ 2).sqrt *
                (∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2).sqrt := h2
            _ = 1 * (∑ i, |mollify ε (fun y => fderiv ℝ g y (b i)) x - fderiv ℝ g x (b i)| ^ 2).sqrt := by
                rw [h_sum_eq_one]
            _ ≤ 1 * (Real.sqrt n * δ') := by
                apply mul_le_mul_of_nonneg_left h_sum_bound zero_le_one
            _ = Real.sqrt n * δ' := one_mul _
      · exact h_bound_sqrt
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδ_top : δ = ⊤
  · subst hδ_top
    exact Filter.Eventually.of_forall (fun _ => le_top)
  have hδ_ne_top : δ ≠ ⊤ := hδ_top
  have hδ2 : 0 < δ / 2 := by
    apply ENNReal.div_pos hδ.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hδ2_ne_top : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδ_ne_top (by norm_num)
  set δr := (δ / 2).toReal with hδr_def
  have hδr_pos : 0 < δr := ENNReal.toReal_pos hδ2.ne' hδ2_ne_top
  obtain ⟨ε₀, hε₀_pos, hε₀_unif⟩ := h_unif_conv_on_K δr hδr_pos
  apply Filter.eventually_of_mem (U := Set.Ioo 0 (min ε₀ 1))
  · exact Ioo_mem_nhdsGT (lt_min hε₀_pos one_pos)
  · intro ε hε
    simp only [Set.mem_Ioo] at hε
    have hε_pos : 0 < ε := by linarith
    have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_lt_1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have h_bound : ∀ x, ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖ ≤ δr := by
      intro x
      by_cases hx : x ∈ K
      · exact le_of_lt (hε₀_unif ε hε_pos hε_lt_ε₀ x hx)
      · obtain ⟨h1, h2⟩ := h_supp_in_K ε hε_pos hε_lt_1 x hx
        simp [h1, h2, hδr_pos.le]
    have hμ_ne_zero : stdGaussianE n ≠ 0 := by
      intro h
      have : (1 : ℝ≥0∞) = 0 := by
        calc (1 : ℝ≥0∞) = stdGaussianE n Set.univ := (measure_univ (μ := stdGaussianE n)).symm
          _ = (0 : Measure (E n)) Set.univ := by rw [h]
          _ = 0 := rfl
      exact one_ne_zero this
    calc eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n)
        ≤ eLpNorm (fun _ => δr) 2 (stdGaussianE n) := by
          apply eLpNorm_mono_ae
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          rw [Real.norm_eq_abs, abs_of_pos hδr_pos]
          exact h_bound x
      _ = ‖δr‖ₑ * (stdGaussianE n Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ_ne_zero]
      _ = ENNReal.ofReal δr := by
          rw [Real.enorm_eq_ofReal (le_of_lt hδr_pos)]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [measure_univ, ENNReal.one_rpow, mul_one]
      _ = δ / 2 := by rw [hδr_def, ENNReal.ofReal_toReal hδ2_ne_top]
      _ ≤ δ := ENNReal.half_le_self
end GaussianSobolev
