-- Prove2me | solution 1 for AccelSGDGrowth.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:41:11.166509+00:00
-- url     : https://prove2.me/submissions/2f02bf2d-f21a-46c4-ba3f-4f5a6c222e4e

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_b1.hex_da.Def_AccelSGDGrowth_GrowthCondition
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Definitions.hex_b3.hex_e1.Def_AccelSGDGrowth_gapV
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7
import Theorems.hex_cb.hex_e5.Thm_AccelSGDGrowth_eq_4_15_4_16
import Theorems.hex_5a.hex_d8.Thm_AccelSGDGrowth_moment_integrability

namespace AccelSGDGrowthThm41

open MeasureTheory AccelSGDGrowth

private lemma integrable_of_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_m : AEStronglyMeasurable u μ) (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) :
    Integrable u μ := by
  refine ((integrable_const (1 : ℝ)).add hu).mono' hu_m (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u ω‖ - 1)]

private lemma integrable_inner_of_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_m : AEStronglyMeasurable u μ) (hv_m : AEStronglyMeasurable v μ)
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hv : Integrable (fun ω => ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω => inner ℝ (u ω) (v ω)) μ := by
  refine ((hu.const_mul (1 / 2)).add (hv.const_mul (1 / 2))).mono'
    (hu_m.inner hv_m) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integrable_norm_sq_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_m : AEStronglyMeasurable u μ) (hv_m : AEStronglyMeasurable v μ)
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hv : Integrable (fun ω => ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖u ω + v ω‖ ^ 2) μ := by
  refine ((hu.const_mul 2).add (hv.const_mul 2)).mono'
    ((hu_m.add hv_m).norm.pow 2) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have htr : ‖u ω + v ω‖ ≤ ‖u ω‖ + ‖v ω‖ := norm_add_le _ _
  nlinarith [norm_nonneg (u ω), norm_nonneg (v ω), norm_nonneg (u ω + v ω),
    sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integrable_norm_sq_smul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖c • u ω‖ ^ 2) μ := by
  have heq : (fun ω => ‖c • u ω‖ ^ 2) = fun ω => c ^ 2 * ‖u ω‖ ^ 2 :=
    funext fun ω => by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]; exact hu.const_mul (c ^ 2)

private lemma integrable_norm_sq_finset_sum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hm : ∀ i ∈ s, AEStronglyMeasurable (u i) μ)
    (hi : ∀ i ∈ s, Integrable (fun ω => ‖u i ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖∑ i ∈ s, u i ω‖ ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsm : AEStronglyMeasurable (fun ω => ∑ i ∈ s, u i ω) μ := by
      have : (fun ω => ∑ i ∈ s, u i ω) = ∑ i ∈ s, u i := funext fun ω => by simp
      rw [this]
      exact Finset.aestronglyMeasurable_sum s fun i his => hm i (Finset.mem_insert_of_mem his)
    have hsi := ih (fun i his => hm i (Finset.mem_insert_of_mem his))
      (fun i his => hi i (Finset.mem_insert_of_mem his))
    have heq : (fun ω => ‖∑ i ∈ insert a s, u i ω‖ ^ 2) =
        fun ω => ‖u a ω + ∑ i ∈ s, u i ω‖ ^ 2 :=
      funext fun ω => by rw [Finset.sum_insert ha]
    rw [heq]
    exact integrable_norm_sq_add (hm a (Finset.mem_insert_self a s)) hsm
      (hi a (Finset.mem_insert_self a s)) hsi

private lemma integral_inner_condExp_zero {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ε w : Ω → EuclideanSpace ℝ (Fin d)}
    (hε_m : AEStronglyMeasurable ε μ) (hε_sq : Integrable (fun ω => ‖ε ω‖ ^ 2) μ)
    (hw_m : StronglyMeasurable[m] w) (hw_sq : Integrable (fun ω => ‖w ω‖ ^ 2) μ)
    (hcond : μ[ε | m] =ᵐ[μ] 0) :
    ∫ ω, inner ℝ (ε ω) (w ω) ∂μ = 0 := by
  have hε_int : Integrable ε μ := integrable_of_norm_sq hε_m hε_sq
  have hinner_eq : (fun ω => inner ℝ (ε ω) (w ω)) =
      fun ω => ∑ j : Fin d, w ω j * ε ω j :=
    funext fun ω => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hinner_eq]
  have hcoord_int : ∀ j : Fin d, Integrable (fun ω => w ω j * ε ω j) μ := fun j => by
    have hproj_cont : Continuous (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (EuclideanSpace.proj j).continuous
    have hwj_m : AEStronglyMeasurable (fun ω => w ω j) μ :=
      (hproj_cont.comp_stronglyMeasurable (hw_m.mono hm)).aestronglyMeasurable
    have hεj_m : AEStronglyMeasurable (fun ω => ε ω j) μ :=
      hproj_cont.comp_aestronglyMeasurable hε_m
    refine ((hw_sq.const_mul (1 / 2)).add (hε_sq.const_mul (1 / 2))).mono'
      (hwj_m.mul hεj_m) (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    have h1 : |w ω j| ≤ ‖w ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w ω) j
    have h2 : |ε ω j| ≤ ‖ε ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ε ω) j
    nlinarith [abs_nonneg (w ω j), abs_nonneg (ε ω j), sq_nonneg (‖w ω‖ - ‖ε ω‖)]
  rw [integral_finsetSum _ fun j _ => hcoord_int j]
  refine Finset.sum_eq_zero fun j _ => ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hεj_int : Integrable (fun ω => ε ω j) μ := pj.integrable_comp hε_int
  have hcond_j : μ[fun ω => ε ω j | m] =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hεj_int (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
    have h1 : ∫ ω in s, pj (ε ω) ∂μ = pj (∫ ω in s, ε ω ∂μ) :=
      pj.integral_comp_comm hε_int.integrableOn
    have h2 : ∫ ω in s, ε ω ∂μ = ∫ ω in s, μ[ε | m] ω ∂μ :=
      (setIntegral_condExp hm hε_int hs).symm
    have h3 : ∫ ω in s, μ[ε | m] ω ∂μ = 0 := by
      rw [setIntegral_congr_ae (hm s hs) (hcond.mono fun ω hω _ => hω)]; simp
    change ∫ ω in s, (0 : ℝ) ∂μ = ∫ ω in s, pj (ε ω) ∂μ
    rw [h1, h2, h3, map_zero]; simp
  have hwj_sm : StronglyMeasurable[m] (fun ω => w ω j) :=
    pj.continuous.comp_stronglyMeasurable hw_m
  have hpull : μ[fun ω => w ω j * ε ω j | m] =ᵐ[μ] fun ω => w ω j * μ[fun ω => ε ω j | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hwj_sm (hcoord_int j) hεj_int
  calc ∫ ω, w ω j * ε ω j ∂μ
      = ∫ ω, μ[fun ω => w ω j * ε ω j | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, w ω j * μ[fun ω => ε ω j | m] ω ∂μ := integral_congr_ae hpull
    _ = ∫ ω, w ω j * (0 : ℝ) ∂μ :=
        integral_congr_ae (hcond_j.mono fun ω hω => by simp [hω])
    _ = 0 := by simp

private lemma z_eq_neg_sum {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) :
    ∀ j : ℕ, z (j + 1) = -(∑ i ∈ Finset.Icc 1 j, a i • g i) := by
  intro j
  induction j with
  | zero =>
    have hz1 : z 1 = 0 :=
      ((eq_4_7 hm a x 1 le_rfl (fun i hi => ha i (Finset.mem_Icc.mp hi).1)).2.2
        rfl (y 1) (z 1)).mp (hrun 1 le_rfl).1
    simp [hz1]
  | succ n ih =>
    have hstep := (hrun (n + 1) (by omega)).2.1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, ih, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    abel

theorem theorem_4_1_impl {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      cumWeight a (k - 1) / cumWeight a k *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2 / 2 - (1 + δ) * a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) *
          ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
        (L * η k ^ 2 / 2 + a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) * sig2 := by
  have hAk : 0 < cumWeight a k := by
    unfold cumWeight
    exact Finset.sum_pos (fun i hi => ha i (Finset.mem_Icc.mp hi).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hL : 0 < L := hm.trans_le hmL
  have hgrad_cont : Continuous (gradient f) := by
    have hlip : ∀ v w : EuclideanSpace ℝ (Fin d), ‖gradient f v - gradient f w‖ ≤ L * ‖v - w‖ := by
      intro v w
      let h : EuclideanSpace ℝ (Fin d) → ℝ := fun t => f t - inner ℝ (gradient f w) t
      have hh_min : ∀ t, h w ≤ h t := fun t => by
        have hsc := hf.2.2 w t
        have hnn : 0 ≤ m / 2 * ‖t - w‖ ^ 2 := by positivity
        dsimp only [h]; rw [inner_sub_right] at hsc; linarith
      have hh_up : h v - h w ≤ L / 2 * ‖v - w‖ ^ 2 := by
        have hsm := hf.2.1 w v
        dsimp only [h]; rw [inner_sub_right] at hsm; linarith
      let dv := gradient f v - gradient f w
      let t0 := v - (1 / L) • dv
      have hh_step : h t0 ≤ h v - 1 / (2 * L) * ‖dv‖ ^ 2 := by
        have hsm := hf.2.1 v t0
        have htv : t0 - v = -((1 / L) • dv) := by dsimp only [t0]; abel
        have hht : h t0 - h v = (f t0 - f v) - inner ℝ (gradient f w) (t0 - v) := by
          have hin := inner_sub_right (𝕜 := ℝ) (gradient f w) t0 v
          dsimp only [h]; linarith
        rw [htv, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow] at hsm
        rw [htv, inner_neg_right, real_inner_smul_right] at hht
        have hdi : inner ℝ (gradient f v) dv - inner ℝ (gradient f w) dv = ‖dv‖ ^ 2 := by
          rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq dv
        have hmul_in : 1 / L * inner ℝ (gradient f v) dv - 1 / L * inner ℝ (gradient f w) dv =
            1 / L * ‖dv‖ ^ 2 := by rw [← mul_sub, hdi]
        have hc : L / 2 * ((1 / L) ^ 2 * ‖dv‖ ^ 2) - 1 / L * ‖dv‖ ^ 2 = -(1 / (2 * L) * ‖dv‖ ^ 2) := by
          field_simp [hL.ne']; ring
        linarith [hsm, hht, hmul_in, hc]
      have hsq : ‖dv‖ ^ 2 ≤ (L * ‖v - w‖) ^ 2 := by
        have h1 : 1 / (2 * L) * ‖dv‖ ^ 2 ≤ L / 2 * ‖v - w‖ ^ 2 := by linarith [hh_min t0, hh_up, hh_step]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
        have hl : 2 * L * (1 / (2 * L) * ‖dv‖ ^ 2) = ‖dv‖ ^ 2 := by field_simp [hL.ne']
        have hr : 2 * L * (L / 2 * ‖v - w‖ ^ 2) = (L * ‖v - w‖) ^ 2 := by ring
        linarith
      change ‖dv‖ ≤ L * ‖v - w‖
      exact le_of_sq_le_sq hsq (mul_nonneg hL.le (norm_nonneg _))
    exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun v w => by
      rw [dist_eq_norm, dist_eq_norm]; exact hlip v w).continuous
  have hmom := fun j hj => moment_integrability hm hmL hδ hsig hf a η ha x y z g hrun hgrowth
    hx1 hx1int xstar j hj
  have hmom_k := hmom k hk
  let ε : Ω → EuclideanSpace ℝ (Fin d) := fun ω => g k ω - gradient f (x k ω)
  let gr : Ω → EuclideanSpace ℝ (Fin d) := fun ω => gradient f (x k ω)
  let uφ : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
    gradient (phiStar m a (fun j => x j ω) k) (z k ω)
  have hε_m : AEStronglyMeasurable ε μ :=
    ((hgrowth k hk).1.mono (𝒢.le (k + 1))).aestronglyMeasurable.sub
      (hgrad_cont.comp_stronglyMeasurable (hmom_k.1.mono (𝒢.le k))).aestronglyMeasurable
  have hε_sq : Integrable (fun ω => ‖ε ω‖ ^ 2) μ := (hgrowth k hk).2.1
  have hgr_sm : StronglyMeasurable[𝒢 k] gr := hgrad_cont.comp_stronglyMeasurable hmom_k.1
  have hgr_sq : Integrable (fun ω => ‖gr ω‖ ^ 2) μ := hmom_k.2.2.2.2.2.2.2.2
  have huφ_eq : uφ = fun ω => (1 / (cumWeight a k * m)) •
      (z k ω + m • ∑ i ∈ Finset.Icc 1 k, a i • x i ω) :=
    funext fun ω =>
      ((eq_4_7 hm a (fun j => x j ω) k hk (fun i hi => ha i (Finset.mem_Icc.mp hi).1)).1
        (z k ω) _ rfl).2.2.2.1
  have hzk_eq : z k = fun ω => -(∑ i ∈ Finset.Icc 1 (k - 1), a i • g i ω) :=
    funext fun ω => by
      have := z_eq_neg_sum hm ha (hrun ω) (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
  have hzk_sm : StronglyMeasurable[𝒢 k] (z k) := by
    rw [hzk_eq]
    have hsum : StronglyMeasurable[𝒢 k] (fun ω => ∑ i ∈ Finset.Icc 1 (k - 1), a i • g i ω) := by
      have : (fun ω => ∑ i ∈ Finset.Icc 1 (k - 1), a i • g i ω) =
          ∑ i ∈ Finset.Icc 1 (k - 1), fun ω => a i • g i ω := funext fun ω => by simp
      rw [this]
      refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hik : i + 1 ≤ k := by have := (Finset.mem_Icc.mp hi).2; omega
      exact ((hgrowth i hi1).1.mono (𝒢.mono hik)).const_smul (a i)
    exact hsum.neg
  have hzk_sq : Integrable (fun ω => ‖z k ω‖ ^ 2) μ := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have : (fun ω => ‖z 1 ω‖ ^ 2) = fun _ => 0 := funext fun ω => by rw [hzk_eq]; simp
      rw [this]; exact integrable_const 0
    · have h := (hmom (k - 1) (by omega)).2.2.2.2.1
      rwa [Nat.sub_add_cancel hk] at h
  have hS_sm : StronglyMeasurable[𝒢 k] (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • x i ω) := by
    have : (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • x i ω) =
        ∑ i ∈ Finset.Icc 1 k, fun ω => a i • x i ω := funext fun ω => by simp
    rw [this]
    refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
    exact ((hmom i (Finset.mem_Icc.mp hi).1).1.mono (𝒢.mono (Finset.mem_Icc.mp hi).2)).const_smul (a i)
  have hS_sq : Integrable (fun ω => ‖∑ i ∈ Finset.Icc 1 k, a i • x i ω‖ ^ 2) μ :=
    integrable_norm_sq_finset_sum (Finset.Icc 1 k) (fun i ω => a i • x i ω)
      (fun i hi => (((hmom i (Finset.mem_Icc.mp hi).1).1.mono (𝒢.le i)).const_smul (a i)).aestronglyMeasurable)
      (fun i hi => integrable_norm_sq_smul (a i) (hmom i (Finset.mem_Icc.mp hi).1).2.1)
  have huφ_sm : StronglyMeasurable[𝒢 k] uφ := by
    rw [huφ_eq]
    exact (hzk_sm.add (hS_sm.const_smul m)).const_smul (1 / (cumWeight a k * m))
  have huφ_sq : Integrable (fun ω => ‖uφ ω‖ ^ 2) μ := by
    rw [huφ_eq]
    refine integrable_norm_sq_smul _ (integrable_norm_sq_add
      (hzk_sm.mono (𝒢.le k)).aestronglyMeasurable
      ((hS_sm.mono (𝒢.le k)).const_smul m).aestronglyMeasurable
      hzk_sq (integrable_norm_sq_smul m hS_sq))
  let c1 : ℝ := -(cumWeight a k * η k * (1 - L * η k / 2)) + a k ^ 2 / (2 * (cumWeight a k * m))
  let c2 : ℝ := cumWeight a k * L * η k ^ 2 / 2 + a k ^ 2 / (2 * (cumWeight a k * m))
  let c3 : ℝ := -(cumWeight a k * η k) + cumWeight a k * L * η k ^ 2 + a k ^ 2 / (cumWeight a k * m)
  let w : Ω → EuclideanSpace ℝ (Fin d) := fun ω => c3 • gr ω + a k • (xstar - uφ ω)
  have hw_sm : StronglyMeasurable[𝒢 k] w :=
    (hgr_sm.const_smul c3).add ((stronglyMeasurable_const.sub huφ_sm).const_smul (a k))
  have hw_sq : Integrable (fun ω => ‖w ω‖ ^ 2) μ := by
    have hxu_sq : Integrable (fun ω => ‖xstar - uφ ω‖ ^ 2) μ := by
      have : (fun ω => ‖xstar - uφ ω‖ ^ 2) = fun ω => ‖xstar + (-1 : ℝ) • uφ ω‖ ^ 2 :=
        funext fun ω => by simp [sub_eq_add_neg]
      rw [this]
      exact integrable_norm_sq_add aestronglyMeasurable_const
        ((huφ_sm.mono (𝒢.le k)).const_smul (-1 : ℝ)).aestronglyMeasurable
        (integrable_const _) (integrable_norm_sq_smul (-1 : ℝ) huφ_sq)
    exact integrable_norm_sq_add
      ((hgr_sm.mono (𝒢.le k)).const_smul c3).aestronglyMeasurable
      (((stronglyMeasurable_const.sub huφ_sm).mono (𝒢.le k)).const_smul (a k)).aestronglyMeasurable
      (integrable_norm_sq_smul c3 hgr_sq) (integrable_norm_sq_smul (a k) hxu_sq)
  have hpt : ∀ ω : Ω,
      cumWeight a k * gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) -
        cumWeight a (k - 1) * gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ≤
      c1 * ‖gr ω‖ ^ 2 + c2 * ‖ε ω‖ ^ 2 + inner ℝ (ε ω) (w ω) := by
    intro ω
    have h416 := (eq_4_15_4_16 hm hmL hf hxstar a η ha _ _ _ _ (hrun ω) k hk).2
    have hgk_eq : g k ω = gr ω + ε ω := by dsimp only [gr, ε]; abel
    have hnorm_g : ‖g k ω‖ ^ 2 = ‖gr ω‖ ^ 2 + 2 * inner ℝ (ε ω) (gr ω) + ‖ε ω‖ ^ 2 := by
      rw [hgk_eq, norm_add_sq_real, real_inner_comm (gr ω) (ε ω)]
    have hin_eg : inner ℝ (ε ω) (g k ω) = inner ℝ (ε ω) (gr ω) + ‖ε ω‖ ^ 2 := by
      rw [hgk_eq, inner_add_right, real_inner_self_eq_norm_sq]
    have hin_ew : inner ℝ (ε ω) (w ω) =
        c3 * inner ℝ (ε ω) (gr ω) + a k * inner ℝ (ε ω) (xstar - uφ ω) := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [ε, gr, uφ] at hnorm_g hin_eg hin_ew ⊢
    rw [hnorm_g, hin_eg] at h416
    have hrhs_id :
        -(cumWeight a k * η k * (1 - L * η k / 2)) *
              (‖gradient f (x k ω)‖ ^ 2 + 2 * inner ℝ (g k ω - gradient f (x k ω)) (gradient f (x k ω)) +
                ‖g k ω - gradient f (x k ω)‖ ^ 2) +
            cumWeight a k * η k *
              (inner ℝ (g k ω - gradient f (x k ω)) (gradient f (x k ω)) +
                ‖g k ω - gradient f (x k ω)‖ ^ 2) +
          a k * inner ℝ (g k ω - gradient f (x k ω))
            (xstar - gradient (phiStar m a (fun j => x j ω) k) (z k ω)) +
        a k ^ 2 / (2 * (cumWeight a k * m)) *
          (‖gradient f (x k ω)‖ ^ 2 + 2 * inner ℝ (g k ω - gradient f (x k ω)) (gradient f (x k ω)) +
            ‖g k ω - gradient f (x k ω)‖ ^ 2) =
        c1 * ‖gradient f (x k ω)‖ ^ 2 + c2 * ‖g k ω - gradient f (x k ω)‖ ^ 2 +
          inner ℝ (g k ω - gradient f (x k ω)) (w ω) := by
      rw [hin_ew]; dsimp only [c1, c2, c3]; ring
    linarith [h416, hrhs_id]
  have hV_k1_int : Integrable (fun ω =>
      gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1)) μ :=
    hmom_k.2.2.2.2.2.2.1.sub hmom_k.2.2.2.2.2.2.2.1
  have hAk1V_int : Integrable (fun ω =>
      cumWeight a (k - 1) *
        gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k) μ := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hA0 : cumWeight a 0 = 0 := by unfold cumWeight; simp
      simp [hA0]
    · have hm1 := hmom (k - 1) (by omega)
      have hVk : Integrable (fun ω =>
          gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k) μ := by
        have h1 := hm1.2.2.2.2.2.2.1; have h2 := hm1.2.2.2.2.2.2.2.1
        rw [Nat.sub_add_cancel hk] at h1 h2
        exact h1.sub h2
      exact hVk.const_mul _
  have hlhs_int : Integrable (fun ω =>
      cumWeight a k * gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) -
        cumWeight a (k - 1) * gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k) μ :=
    (hV_k1_int.const_mul _).sub hAk1V_int
  have hcross_int : Integrable (fun ω => inner ℝ (ε ω) (w ω)) μ :=
    integrable_inner_of_norm_sq hε_m (hw_sm.mono (𝒢.le k)).aestronglyMeasurable hε_sq hw_sq
  have h12_int : Integrable (fun ω => c1 * ‖gr ω‖ ^ 2 + c2 * ‖ε ω‖ ^ 2) μ :=
    (hgr_sq.const_mul c1).add (hε_sq.const_mul c2)
  have hrhs_int : Integrable (fun ω => c1 * ‖gr ω‖ ^ 2 + c2 * ‖ε ω‖ ^ 2 + inner ℝ (ε ω) (w ω)) μ :=
    h12_int.add hcross_int
  have hint_le := integral_mono hlhs_int hrhs_int hpt
  rw [integral_sub (hV_k1_int.const_mul _) hAk1V_int, integral_const_mul, integral_const_mul,
    integral_add h12_int hcross_int, integral_add (hgr_sq.const_mul c1) (hε_sq.const_mul c2),
    integral_const_mul, integral_const_mul] at hint_le
  have hcross0 : ∫ ω, inner ℝ (ε ω) (w ω) ∂μ = 0 :=
    integral_inner_condExp_zero (𝒢.le k) hε_m hε_sq hw_sm hw_sq (hgrowth k hk).2.2.1
  have hε_bound : ∫ ω, ‖ε ω‖ ^ 2 ∂μ ≤ δ * (∫ ω, ‖gr ω‖ ^ 2 ∂μ) + sig2 := by
    have h1 : ∫ ω, ‖ε ω‖ ^ 2 ∂μ = ∫ ω, μ[fun ω => ‖ε ω‖ ^ 2 | 𝒢 k] ω ∂μ :=
      (integral_condExp (𝒢.le k)).symm
    have h2 : ∫ ω, μ[fun ω => ‖ε ω‖ ^ 2 | 𝒢 k] ω ∂μ ≤
        ∫ ω, (δ * ‖gr ω‖ ^ 2 + sig2) ∂μ :=
      integral_mono_ae integrable_condExp ((hgr_sq.const_mul δ).add (integrable_const sig2))
        (hgrowth k hk).2.2.2
    rw [integral_add (hgr_sq.const_mul δ) (integrable_const sig2), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h2
    linarith
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hmul_ε : c2 * ∫ ω, ‖ε ω‖ ^ 2 ∂μ ≤ c2 * (δ * (∫ ω, ‖gr ω‖ ^ 2 ∂μ) + sig2) :=
    mul_le_mul_of_nonneg_left hε_bound hc2_nn
  have hAk_le : cumWeight a k *
        ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      cumWeight a (k - 1) *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ +
        (c1 + c2 * δ) * ∫ ω, ‖gr ω‖ ^ 2 ∂μ + c2 * sig2 := by
    linarith [hint_le, hcross0, hmul_ε]
  have hdiv := div_le_div_of_nonneg_right hAk_le hAk.le
  rw [mul_div_cancel_left₀ _ hAk.ne'] at hdiv
  have hrhs_eq : (cumWeight a (k - 1) *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ +
        (c1 + c2 * δ) * ∫ ω, ‖gr ω‖ ^ 2 ∂μ + c2 * sig2) / cumWeight a k =
      cumWeight a (k - 1) / cumWeight a k *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2 / 2 - (1 + δ) * a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) *
          ∫ ω, ‖gr ω‖ ^ 2 ∂μ +
        (L * η k ^ 2 / 2 + a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) * sig2 := by
    dsimp only [c1, c2]
    field_simp [hAk.ne', hm.ne']
    ring
  linarith

end AccelSGDGrowthThm41

open MeasureTheory AccelSGDGrowth

theorem solution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      cumWeight a (k - 1) / cumWeight a k *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2 / 2 - (1 + δ) * a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) *
          ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
        (L * η k ^ 2 / 2 + a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) * sig2 :=
  AccelSGDGrowthThm41.theorem_4_1_impl hm hmL hδ hsig hf a η ha x y z g hrun hgrowth
    hx1 hx1int hxstar k hk
