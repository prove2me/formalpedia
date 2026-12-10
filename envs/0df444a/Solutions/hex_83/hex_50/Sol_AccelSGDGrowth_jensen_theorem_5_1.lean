-- Prove2me | solution 1 for AccelSGDGrowth.jensen_theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:41:12.484871+00:00
-- url     : https://prove2.me/submissions/c6417705-ef02-4b67-9750-49ab6aa85c19

import Mathlib
import Definitions.hex_ae.hex_aa.Def_AccelSGDGrowth_TailDAMSetting
import Definitions.hex_78.hex_8a.Def_AccelSGDGrowth_tailAverage
import Theorems.hex_5a.hex_d8.Thm_AccelSGDGrowth_moment_integrability

namespace AccelSGDGrowthJen51

open MeasureTheory AccelSGDGrowth

private lemma scheduleW_nonneg (γ₄ α : ℝ) (k t : ℕ) : 0 ≤ scheduleW γ₄ α k t := by
  unfold scheduleW
  split_ifs <;> norm_num

private lemma totalWeight_pos (γ₄ α : ℝ) (k : ℕ) (hk : 1 ≤ k) : 0 < totalWeight γ₄ α k := by
  unfold totalWeight
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have hwk : scheduleW γ₄ α k k = 1 := by
    unfold scheduleW
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · rfl
    · exfalso; exact h3 (not_lt.mp h1)
  have hle : scheduleW γ₄ α k k ≤ ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t :=
    Finset.single_le_sum (fun t _ => scheduleW_nonneg γ₄ α k t) hk_mem
  linarith

private lemma classF_pl {d : ℕ} {m L : ℝ} (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (u : EuclideanSpace ℝ (Fin d)) :
    f u - f xstar ≤ 1 / (2 * m) * ‖gradient f u‖ ^ 2 := by
  have hsc := hf.2.2 u xstar
  have hsq : 0 ≤ m / 2 * ‖(xstar - u) + (1 / m) • gradient f u‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, real_inner_comm (gradient f u) (xstar - u)] at hsq
  have h1 : m / 2 * (‖xstar - u‖ ^ 2 + 2 * (1 / m * inner ℝ (gradient f u) (xstar - u)) +
      (1 / m) ^ 2 * ‖gradient f u‖ ^ 2) =
      m / 2 * ‖xstar - u‖ ^ 2 + inner ℝ (gradient f u) (xstar - u) +
        1 / (2 * m) * ‖gradient f u‖ ^ 2 := by
    field_simp [hm.ne']
  linarith

private lemma classF_convex_comb {d : ℕ} {m L : ℝ} (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    (s : Finset ℕ) (w : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin d))
    (hw : ∀ t ∈ s, 0 ≤ w t) (hsum : ∑ t ∈ s, w t = 1) :
    f (∑ t ∈ s, w t • v t) ≤ ∑ t ∈ s, w t * f (v t) := by
  set xbar := ∑ t ∈ s, w t • v t
  have hterm : ∀ t ∈ s, w t * f xbar + w t * inner ℝ (gradient f xbar) (v t - xbar) ≤ w t * f (v t) := by
    intro t ht
    have hsc := hf.2.2 xbar (v t)
    have hnn : 0 ≤ m / 2 * ‖v t - xbar‖ ^ 2 := by positivity
    have hconv : f xbar + inner ℝ (gradient f xbar) (v t - xbar) ≤ f (v t) := by linarith
    have := mul_le_mul_of_nonneg_left hconv (hw t ht)
    linarith
  have hle := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hle
  have hzero : ∑ t ∈ s, w t * inner ℝ (gradient f xbar) (v t - xbar) = 0 := by
    have h1 : ∑ t ∈ s, w t * inner ℝ (gradient f xbar) (v t - xbar) =
        inner ℝ (gradient f xbar) (∑ t ∈ s, w t • (v t - xbar)) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun t _ => (real_inner_smul_right _ _ _).symm
    have h2 : ∑ t ∈ s, w t • (v t - xbar) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
      exact sub_self xbar
    rw [h1, h2, inner_zero_right]
  linarith

theorem jensen_theorem_5_1_impl {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 α : ℝ} (hm : 0 < m) (hmL : m ≤ L) {a η : ℕ → ℝ}
    {x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hset : TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g)
    {xstar : EuclideanSpace ℝ (Fin d)} (_hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
      1 / totalWeight (2 * L * (1 + δ)) α k *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, (f (x t ω) - f xstar) ∂μ ∧
    1 / totalWeight (2 * L * (1 + δ)) α k *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, (f (x t ω) - f xstar) ∂μ ≤
      1 / (2 * m * totalWeight (2 * L * (1 + δ)) α k) *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ := by
  obtain ⟨hf, hδ, hsig, _, ha, hrun, hgrowth, hx1, hx1int, _, _⟩ := hset
  set γ₄ : ℝ := 2 * L * (1 + δ)
  set W : ℝ := totalWeight γ₄ α k
  have hW : 0 < W := totalWeight_pos γ₄ α k hk
  have hmom := fun t ht => moment_integrability hm hmL hδ hsig hf a η ha x y z g hrun hgrowth
    hx1 hx1int xstar t ht
  have hfx_int : ∀ t ∈ Finset.Icc 1 k, Integrable (fun ω => f (x t ω) - f xstar) μ := fun t ht =>
    (hmom t (Finset.mem_Icc.mp ht).1).2.2.2.2.2.1.sub (integrable_const _)
  have hgr_int : ∀ t ∈ Finset.Icc 1 k, Integrable (fun ω => ‖gradient f (x t ω)‖ ^ 2) μ := fun t ht =>
    (hmom t (Finset.mem_Icc.mp ht).1).2.2.2.2.2.2.2.2
  have hpt_jensen : ∀ ω : Ω,
      f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar ≤
      1 / W * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * (f (x t ω) - f xstar) := by
    intro ω
    have htail : tailAverage γ₄ α (fun t => x t ω) k =
        ∑ t ∈ Finset.Icc 1 k, (scheduleW γ₄ α k t / W) • x t ω := by
      unfold tailAverage
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul]; congr 1; ring
    have hw_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ scheduleW γ₄ α k t / W := fun t _ =>
      div_nonneg (scheduleW_nonneg γ₄ α k t) hW.le
    have hw_sum : ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t / W = 1 := by
      rw [← Finset.sum_div]; exact div_self hW.ne'
    have hconv := classF_convex_comb hm hf (Finset.Icc 1 k)
      (fun t => scheduleW γ₄ α k t / W) (fun t => x t ω) hw_nn hw_sum
    rw [← htail] at hconv
    have hsub : ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t / W * f (x t ω) - f xstar =
        1 / W * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * (f (x t ω) - f xstar) := by
      calc ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t / W * f (x t ω) - f xstar
          = ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t / W * f (x t ω) -
              ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t / W * f xstar := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
        _ = ∑ t ∈ Finset.Icc 1 k, (scheduleW γ₄ α k t / W * f (x t ω) -
              scheduleW γ₄ α k t / W * f xstar) := (Finset.sum_sub_distrib _ _).symm
        _ = 1 / W * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * (f (x t ω) - f xstar) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hxbar_int : Integrable (fun ω => f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) μ := by
    have hxbar_aem : AEStronglyMeasurable (fun ω => tailAverage γ₄ α (fun t => x t ω) k) μ := by
      have heq : (fun ω => tailAverage γ₄ α (fun t => x t ω) k) =
          (1 / W) • ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t • x t :=
        funext fun ω => by unfold tailAverage; simp [W]
      rw [heq]
      refine (Finset.aestronglyMeasurable_sum _ fun t ht => ?_).const_smul (1 / W)
      exact (((hmom t (Finset.mem_Icc.mp ht).1).1.mono (𝒢.le t)).const_smul _).aestronglyMeasurable
    have hrhs_int : Integrable (fun ω =>
        1 / W * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * (f (x t ω) - f xstar)) μ :=
      (integrable_finsetSum _ fun t ht => (hfx_int t ht).const_mul _).const_mul _
    refine hrhs_int.mono' ((hf.1.continuous.comp_aestronglyMeasurable hxbar_aem).sub
      aestronglyMeasurable_const) (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar :=
      sub_nonneg.mpr (_hxstar (Set.mem_univ _))
    rw [Real.norm_of_nonneg hnn]
    exact hpt_jensen ω
  constructor
  · have hrhs_int : Integrable (fun ω =>
        1 / W * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * (f (x t ω) - f xstar)) μ :=
      (integrable_finsetSum _ fun t ht => (hfx_int t ht).const_mul _).const_mul _
    have hle := integral_mono hxbar_int hrhs_int hpt_jensen
    rw [integral_const_mul, integral_finsetSum _ fun t ht => (hfx_int t ht).const_mul _] at hle
    simp_rw [integral_const_mul] at hle
    exact hle
  · have hsum_le : ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * ∫ ω, (f (x t ω) - f xstar) ∂μ ≤
        1 / (2 * m) * ∑ t ∈ Finset.Icc 1 k,
          scheduleW γ₄ α k t * ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hpl := integral_mono (hfx_int t ht) ((hgr_int t ht).const_mul (1 / (2 * m)))
        (fun ω => classF_pl hm hf (x t ω))
      rw [integral_const_mul] at hpl
      have hmul := mul_le_mul_of_nonneg_left hpl (scheduleW_nonneg γ₄ α k t)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / W by positivity)
    have hcoeff : 1 / W * (1 / (2 * m) *
          ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ) =
        1 / (2 * m * W) *
          ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ := by ring
    linarith

end AccelSGDGrowthJen51

open MeasureTheory AccelSGDGrowth

theorem solution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 α : ℝ} (hm : 0 < m) (hmL : m ≤ L) {a η : ℕ → ℝ}
    {x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hset : TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
      1 / totalWeight (2 * L * (1 + δ)) α k *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, (f (x t ω) - f xstar) ∂μ ∧
    1 / totalWeight (2 * L * (1 + δ)) α k *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, (f (x t ω) - f xstar) ∂μ ≤
      1 / (2 * m * totalWeight (2 * L * (1 + δ)) α k) *
        ∑ t ∈ Finset.Icc 1 k,
          scheduleW (2 * L * (1 + δ)) α k t * ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ :=
  AccelSGDGrowthJen51.jensen_theorem_5_1_impl hm hmL hset hxstar k hk
