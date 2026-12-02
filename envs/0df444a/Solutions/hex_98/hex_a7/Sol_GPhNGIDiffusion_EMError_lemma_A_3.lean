-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:41:40.373048+00:00
-- url     : https://prove2.me/submissions/f4e4632b-4593-48b7-8104-acd62c6cba4f

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov


open MeasureTheory Set

namespace A3

/-- Integral form of Grönwall's inequality. -/
lemma gronwall_int (y A : ℝ → ℝ) (hy : Continuous y) (hA : Continuous A) (L : ℝ) (hL : 0 ≤ L)
    (s : ℝ) (hs : 0 ≤ s) (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t)
    (h : ∀ t ∈ Icc 0 s, y t ≤ A t + L * ∫ u in (0 : ℝ)..t, y u) :
    ∫ u in (0 : ℝ)..s, y u ≤ Real.exp (L * s) * ∫ u in (0 : ℝ)..s, A u := by
  set F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, y u with hFdef
  set G : ℝ → ℝ := fun t => Real.exp (-(L * t)) * F t with hGdef
  have hF : ∀ t, HasDerivAt F (y t) t := fun t => (hy.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hG : ∀ t, HasDerivAt G (Real.exp (-(L * t)) * (y t - L * F t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-(L * t))) (Real.exp (-(L * t)) * (-L)) t := by
      have h0 := ((hasDerivAt_id' t).const_mul L).neg
      rw [mul_one] at h0
      exact h0.exp
    exact (h1.mul (hF t)).congr_deriv (by ring)
  have hGcont : Continuous fun t => Real.exp (-(L * t)) * (y t - L * F t) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hG t) (hGcont.intervalIntegrable _ _)
  have hG0 : G 0 = 0 := by simp [hGdef, hFdef]
  have hmono : ∫ t in (0 : ℝ)..s, Real.exp (-(L * t)) * (y t - L * F t)
      ≤ ∫ t in (0 : ℝ)..s, A t := by
    apply intervalIntegral.integral_mono_on hs (hGcont.intervalIntegrable _ _)
      (hA.intervalIntegrable _ _)
    intro t ht
    have h1 := h t ht
    have he : Real.exp (-(L * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hepos := Real.exp_pos (-(L * t))
    have hA' := hA0 t ht
    calc Real.exp (-(L * t)) * (y t - L * F t) ≤ Real.exp (-(L * t)) * A t :=
          mul_le_mul_of_nonneg_left (by simp only [hFdef]; linarith) hepos.le
      _ ≤ A t := by nlinarith
  rw [hint, hG0, sub_zero] at hmono
  have hFs : F s = Real.exp (L * s) * G s := by
    simp only [hGdef]; rw [← mul_assoc, ← Real.exp_add]; simp
  change F s ≤ _
  rw [hFs]
  exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- Jensen's inequality for time integrals. -/
lemma pow_integral_le (A : ℝ → ℝ) (hA : Continuous A) (s : ℝ) (hs : 0 ≤ s)
    (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t) (n : ℕ) :
    (∫ u in (0 : ℝ)..s, A u) ^ (n + 1) ≤ s ^ n * ∫ u in (0 : ℝ)..s, A u ^ (n + 1) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hJ := (convexOn_pow (n + 1)).map_set_average_le (μ := volume) (t := Ioc 0 s) (f := A)
    ((continuous_pow (n + 1)).continuousOn) isClosed_Ici (by simp [hpos]) (by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hA0 t ⟨ht.1.le, ht.2⟩)
    ((hA.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((hA.pow (n + 1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq, smul_eq_mul,
    Real.volume_real_Ioc, sub_zero, max_eq_left hpos.le] at hJ
  rw [← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hs] at hJ
  set I := ∫ u in (0 : ℝ)..s, A u
  set J := ∫ u in (0 : ℝ)..s, A u ^ (n + 1)
  rw [mul_pow, inv_pow] at hJ
  have hsn : 0 < s ^ (n + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hJ hsn.le
  rw [← mul_assoc, mul_inv_cancel₀ hsn.ne', one_mul] at this
  calc I ^ (n + 1) ≤ s ^ (n + 1) * (s⁻¹ * J) := this
    _ = s ^ n * J := by field_simp; ring

end A3


open GPhNGIDiffusion.EMError MeasureTheory Set Matrix
open scoped NNReal RealInnerProductSpace

namespace A3

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def mvC (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

lemma mv_eq (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : mv A x = mvC A x := rfl

lemma norm_mv_le (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ‖mv A x‖ ≤ ‖mvC A‖ * ‖x‖ := by
  rw [mv_eq]; exact (mvC A).le_opNorm x

noncomputable def oneE (d : ℕ) : E d := WithLp.toLp 2 (fun _ => 1)

lemma abs_sum_le (v : E d) : |∑ i, v i| ≤ ‖oneE d‖ * ‖v‖ := by
  have : ⟪oneE d, v⟫ = ∑ i, v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [oneE, dotProduct]
  rw [← this]; exact abs_real_inner_le_norm _ _

lemma drift_sub (M : Model d) (y z : E d) :
    M.drift y - M.drift z = -mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) •
      WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  ext i
  simp only [Model.drift, mv, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma drift_lip (M : Model d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : E d,
    ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖ := by
  set W : E d := WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p)
  refine ⟨‖mvC M.R‖ + ‖oneE d‖ * ‖W‖, by positivity, fun y z => ?_⟩
  rw [drift_sub]
  have h1 : |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ ‖oneE d‖ * ‖y - z‖ := by
    refine (show |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ |∑ i, y i - ∑ i, z i| by
      rw [max_comm 0 (∑ i, y i), max_comm 0 (∑ i, z i)]
      exact abs_max_sub_max_le_abs _ _ _).trans ?_
    have : ∑ i, y i - ∑ i, z i = ∑ i, (y - z) i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [this]; exact abs_sum_le _
  calc ‖-mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) • W‖
      ≤ ‖mv M.R (y - z)‖ + |max 0 (∑ i, y i) - max 0 (∑ i, z i)| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖mvC M.R‖ * ‖y - z‖ + ‖oneE d‖ * ‖y - z‖ * ‖W‖ := by
        gcongr
        · exact norm_mv_le _ _
    _ = (‖mvC M.R‖ + ‖oneE d‖ * ‖W‖) * ‖y - z‖ := by ring

lemma drift_cont (M : Model d) : Continuous M.drift := by
  obtain ⟨L, hL, h⟩ := drift_lip M
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun y z => by
    rw [dist_eq_norm, dist_eq_norm]; exact h y z).continuous

/-- the driving function `A(u) = u|g(x)| + |σB_u|` -/
noncomputable def Af (M : Model d) (x : E d) (Bp : ℝ≥0 → E d) (u : ℝ) : ℝ :=
  u * ‖M.drift x‖ + ‖mv M.σ (Bp (Real.toNNReal u))‖

lemma Af_cont (M : Model d) (x : E d) (Bp : ℝ≥0 → E d) (hB : Continuous Bp) :
    Continuous (Af M x Bp) := by
  unfold Af
  have : Continuous fun u : ℝ => mv M.σ (Bp (Real.toNNReal u)) := by
    simp only [mv_eq]; exact (mvC M.σ).continuous.comp (hB.comp continuous_real_toNNReal)
  fun_prop

lemma Af_nonneg (M : Model d) (x : E d) (Bp : ℝ≥0 → E d) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Af M x Bp u := by unfold Af; positivity

section path

variable (M : Model d) (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ y z : E d, ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖)
  (x : E d) (Xp Bp : ℝ≥0 → E d) (hXc : Continuous Xp) (hBc : Continuous Bp)
  (hX : ∀ t : ℝ≥0, Xp t = x + (∫ s in (0 : ℝ)..(t : ℝ), M.drift (Xp (Real.toNNReal s)))
    + mv M.σ (Bp t))

include hL hLip hXc hBc hX

lemma path_basic (t : ℝ) (ht : 0 ≤ t) :
    ‖Xp (Real.toNNReal t) - x‖ ≤ Af M x Bp t
      + L * ∫ u in (0 : ℝ)..t, ‖Xp (Real.toNNReal u) - x‖ := by
  have hfc : Continuous fun u : ℝ => M.drift (Xp (Real.toNNReal u)) :=
    (drift_cont M).comp (hXc.comp continuous_real_toNNReal)
  have hyc : Continuous fun u : ℝ => ‖Xp (Real.toNNReal u) - x‖ := by
    have := hXc.comp continuous_real_toNNReal; fun_prop
  have heq := hX (Real.toNNReal t)
  rw [Real.coe_toNNReal t ht] at heq
  have h1 : Xp (Real.toNNReal t) - x = (∫ s in (0 : ℝ)..t, M.drift (Xp (Real.toNNReal s)))
      + mv M.σ (Bp (Real.toNNReal t)) := by rw [heq]; abel
  have h2 : ‖∫ s in (0 : ℝ)..t, M.drift (Xp (Real.toNNReal s))‖
      ≤ ∫ s in (0 : ℝ)..t, ‖M.drift (Xp (Real.toNNReal s))‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have h3 : ∫ s in (0 : ℝ)..t, ‖M.drift (Xp (Real.toNNReal s))‖
      ≤ ∫ s in (0 : ℝ)..t, (‖M.drift x‖ + L * ‖Xp (Real.toNNReal s) - x‖) := by
    refine intervalIntegral.integral_mono_on ht ((hfc.norm).intervalIntegrable _ _)
      ((show Continuous fun s : ℝ => ‖M.drift x‖ + L * ‖Xp (Real.toNNReal s) - x‖ from
        continuous_const.add (continuous_const.mul hyc)).intervalIntegrable _ _) ?_
    intro u _
    have := hLip (Xp (Real.toNNReal u)) x
    have := norm_sub_norm_le (M.drift (Xp (Real.toNNReal u))) (M.drift x)
    linarith
  have h4 : ∫ s in (0 : ℝ)..t, (‖M.drift x‖ + L * ‖Xp (Real.toNNReal s) - x‖)
      = t * ‖M.drift x‖ + L * ∫ s in (0 : ℝ)..t, ‖Xp (Real.toNNReal s) - x‖ := by
    rw [intervalIntegral.integral_add (f := fun _ => ‖M.drift x‖)
      (g := fun s => L * ‖Xp (Real.toNNReal s) - x‖) intervalIntegrable_const
      ((show Continuous fun s : ℝ => L * ‖Xp (Real.toNNReal s) - x‖ from
        continuous_const.mul hyc).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
  rw [h1]
  unfold Af
  calc ‖(∫ s in (0 : ℝ)..t, M.drift (Xp (Real.toNNReal s))) + mv M.σ (Bp (Real.toNNReal t))‖
      ≤ ‖∫ s in (0 : ℝ)..t, M.drift (Xp (Real.toNNReal s))‖ + ‖mv M.σ (Bp (Real.toNNReal t))‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

lemma path_int (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖
      ≤ Real.exp L * ∫ u in (0 : ℝ)..s, Af M x Bp u := by
  have hyc : Continuous fun u : ℝ => ‖Xp (Real.toNNReal u) - x‖ := by
    have := hXc.comp continuous_real_toNNReal; fun_prop
  have hg := gronwall_int (fun u => ‖Xp (Real.toNNReal u) - x‖) (Af M x Bp) hyc
    (Af_cont M x Bp hBc) L hL s hs0 (fun t ht => Af_nonneg M x Bp ht.1)
    (fun t ht => path_basic M L hL hLip x Xp Bp hXc hBc hX t ht.1)
  have hA : 0 ≤ ∫ u in (0 : ℝ)..s, Af M x Bp u :=
    intervalIntegral.integral_nonneg hs0 fun u hu => Af_nonneg M x Bp hu.1
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ hA)
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma path_bound (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖Xp (Real.toNNReal s) - x‖ ≤ Af M x Bp s + L * Real.exp L * ∫ u in (0 : ℝ)..s, Af M x Bp u := by
  have h1 := path_basic M L hL hLip x Xp Bp hXc hBc hX s hs0
  have h2 := path_int M L hL hLip x Xp Bp hXc hBc hX s hs0 hs1
  have := mul_le_mul_of_nonneg_left h2 hL
  linarith

/-- the `(n+1)`-th power of the pathwise bound -/
lemma path_pow (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ‖Xp (Real.toNNReal s) - x‖ ^ (n + 1) ≤ 2 ^ n * (Af M x Bp s ^ (n + 1)
      + (L * Real.exp L) ^ (n + 1) * ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1)) := by
  have hb := path_bound M L hL hLip x Xp Bp hXc hBc hX s hs0 hs1
  have hA0 := Af_nonneg M x Bp hs0
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..s, Af M x Bp u :=
    intervalIntegral.integral_nonneg hs0 fun u hu => Af_nonneg M x Bp hu.1
  have hK : 0 ≤ L * Real.exp L := by positivity
  have hJ := pow_integral_le (Af M x Bp) (Af_cont M x Bp hBc) s hs0
    (fun t ht => Af_nonneg M x Bp ht.1) n
  have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1) :=
    intervalIntegral.integral_nonneg hs0 fun u hu => pow_nonneg (Af_nonneg M x Bp hu.1) _
  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs0 hs1
  calc ‖Xp (Real.toNNReal s) - x‖ ^ (n + 1)
      ≤ (Af M x Bp s + L * Real.exp L * ∫ u in (0 : ℝ)..s, Af M x Bp u) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ 2 ^ (n + 1 - 1) * (Af M x Bp s ^ (n + 1)
          + (L * Real.exp L * ∫ u in (0 : ℝ)..s, Af M x Bp u) ^ (n + 1)) :=
        add_pow_le hA0 (by positivity) _
    _ ≤ 2 ^ n * (Af M x Bp s ^ (n + 1)
          + (L * Real.exp L) ^ (n + 1) * ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1)) := by
        rw [Nat.add_sub_cancel, mul_pow]
        gcongr
        calc (∫ u in (0 : ℝ)..s, Af M x Bp u) ^ (n + 1)
            ≤ s ^ n * ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1) := hJ
          _ ≤ 1 * ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hsn hJ0
          _ = _ := one_mul _

end path

end A3


open GPhNGIDiffusion.EMError MeasureTheory Set Matrix
open scoped NNReal RealInnerProductSpace

namespace A3

variable {d : ℕ}

section path2

variable (M : Model d) (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ y z : E d, ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖)
  (x : E d) (Xp Bp : ℝ≥0 → E d) (hXc : Continuous Xp) (hBc : Continuous Bp)
  (hX : ∀ t : ℝ≥0, Xp t = x + (∫ s in (0 : ℝ)..(t : ℝ), M.drift (Xp (Real.toNNReal s)))
    + mv M.σ (Bp t))

include hL hLip hXc hBc hX

lemma path_em (hB0 : Bp 0 = 0) (η : ℝ≥0) (hη1 : (η : ℝ) ≤ 1) (n : ℕ) :
    ‖Xp η - (x + (η : ℝ) • M.drift x + mv M.σ (Bp η - Bp 0))‖ ^ (n + 1)
      ≤ L ^ (n + 1) * (η : ℝ) ^ n * (2 ^ n * (1 + (L * Real.exp L) ^ (n + 1)))
        * ∫ u in (0 : ℝ)..(η : ℝ), Af M x Bp u ^ (n + 1) := by
  set s : ℝ := (η : ℝ) with hs
  have hs0 : 0 ≤ s := η.2
  have hfc : Continuous fun u : ℝ => M.drift (Xp (Real.toNNReal u)) :=
    (drift_cont M).comp (hXc.comp continuous_real_toNNReal)
  have hyc : Continuous fun u : ℝ => ‖Xp (Real.toNNReal u) - x‖ := by
    have := hXc.comp continuous_real_toNNReal; fun_prop
  -- the difference is an integral
  have hD : Xp η - (x + s • M.drift x + mv M.σ (Bp η - Bp 0))
      = ∫ u in (0 : ℝ)..s, (M.drift (Xp (Real.toNNReal u)) - M.drift x) := by
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, hB0, sub_zero, hX η]
    abel
  have hDn : ‖Xp η - (x + s • M.drift x + mv M.σ (Bp η - Bp 0))‖
      ≤ L * ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖ := by
    rw [hD, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hs0).trans ?_
    refine intervalIntegral.integral_mono_on hs0 ((hfc.sub continuous_const).norm.intervalIntegrable _ _)
      ((show Continuous fun u : ℝ => L * ‖Xp (Real.toNNReal u) - x‖ from
        continuous_const.mul hyc).intervalIntegrable _ _) ?_
    intro u _
    exact hLip _ _
  set J := ∫ u in (0 : ℝ)..s, Af M x Bp u ^ (n + 1)
  set K := L * Real.exp L
  have hAc := Af_cont M x Bp hBc
  have hJu : ∀ u ∈ Icc (0 : ℝ) s, ∫ v in (0 : ℝ)..u, Af M x Bp v ^ (n + 1) ≤ J := by
    intro u hu
    apply intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        pow_nonneg (Af_nonneg M x Bp ht.1.le) _
    · exact (hAc.pow _).intervalIntegrable _ _
  have hyn : ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖ ^ (n + 1)
      ≤ 2 ^ n * (1 + K ^ (n + 1)) * J := by
    have h1 : ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖ ^ (n + 1)
        ≤ ∫ u in (0 : ℝ)..s, 2 ^ n * (Af M x Bp u ^ (n + 1) + K ^ (n + 1) * J) := by
      refine intervalIntegral.integral_mono_on hs0 ((hyc.pow _).intervalIntegrable _ _)
        ((show Continuous fun u : ℝ => 2 ^ n * (Af M x Bp u ^ (n + 1) + K ^ (n + 1) * J) by
          fun_prop).intervalIntegrable _ _) ?_
      intro u hu
      have hp := path_pow M L hL hLip x Xp Bp hXc hBc hX u hu.1 (hu.2.trans hη1) n
      have := hJu u hu
      have hK : 0 ≤ K ^ (n + 1) := by positivity
      calc _ ≤ _ := hp
        _ ≤ _ := by gcongr
    have h2 : ∫ u in (0 : ℝ)..s, 2 ^ n * (Af M x Bp u ^ (n + 1) + K ^ (n + 1) * J)
        = 2 ^ n * (J + K ^ (n + 1) * J * s) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (f := fun u => Af M x Bp u ^ (n + 1))
          (g := fun _ => K ^ (n + 1) * J)
          ((show Continuous fun u => Af M x Bp u ^ (n + 1) from hAc.pow _).intervalIntegrable _ _)
          intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hs0 fun u hu =>
      pow_nonneg (Af_nonneg M x Bp hu.1) _
    have h3 : K ^ (n + 1) * J * s ≤ K ^ (n + 1) * J := by
      have : 0 ≤ K ^ (n + 1) * J := by positivity
      nlinarith
    rw [h2] at h1
    have h4 : 2 ^ n * (J + K ^ (n + 1) * J * s) ≤ 2 ^ n * (1 + K ^ (n + 1)) * J := by
      have : (0 : ℝ) ≤ 2 ^ n := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add_left h3 J) this
      linarith [show 2 ^ n * (J + K ^ (n + 1) * J) = 2 ^ n * (1 + K ^ (n + 1)) * J by ring]
    linarith
  have hJen := pow_integral_le (fun u => ‖Xp (Real.toNNReal u) - x‖) hyc s hs0
    (fun t _ => norm_nonneg _) n
  calc ‖Xp η - (x + s • M.drift x + mv M.σ (Bp η - Bp 0))‖ ^ (n + 1)
      ≤ (L * ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hDn _
    _ = L ^ (n + 1) * (∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖) ^ (n + 1) := mul_pow _ _ _
    _ ≤ L ^ (n + 1) * (s ^ n * ∫ u in (0 : ℝ)..s, ‖Xp (Real.toNNReal u) - x‖ ^ (n + 1)) := by
        gcongr
    _ ≤ L ^ (n + 1) * (s ^ n * (2 ^ n * (1 + K ^ (n + 1)) * J)) := by gcongr
    _ = _ := by ring

end path2

end A3


open GPhNGIDiffusion.EMError MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal RealInnerProductSpace

namespace A3

variable {d : ℕ}

/-- the `2k`-th absolute moment of the standard normal law -/
noncomputable def mG (k : ℕ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y ^ (2 * k)) ∂(gaussianReal 0 1)

lemma mG_ne_top (k : ℕ) : mG k ≠ ∞ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [mG]
  have hmem : MemLp (id : ℝ → ℝ) ((2 * k : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
    simpa using this
  have hint := hmem.integrable_norm_pow (by omega)
  have : mG k = ∫⁻ y, ENNReal.ofReal (‖id y‖ ^ (2 * k)) ∂(gaussianReal 0 1) := by
    unfold mG
    congr 1; ext y
    congr 1
    simp only [id, Real.norm_eq_abs, pow_mul, sq_abs]
  rw [this]
  have h2 := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h2
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
  congr 1; ext y
  rw [Real.enorm_eq_ofReal (by positivity)]

lemma ofReal_mG (k : ℕ) : ENNReal.ofReal (mG k).toReal = mG k := ENNReal.ofReal_toReal (mG_ne_top k)

section brown

variable {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
  (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian Pr B)

include hB

lemma coord_moment (i : Fin d) (u : ℝ≥0) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (B u ω i ^ (2 * k)) ∂Pr = ENNReal.ofReal ((u : ℝ) ^ k) * mG k := by
  have hlaw : HasLaw (fun ω => B u ω i) (gaussianReal 0 u) Pr :=
    (hB.2.2.1 i).toIsPreBrownianReal.hasLaw_eval u
  have hf : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (2 * k)) := by fun_prop
  rw [hlaw.lintegral_comp (f := fun y : ℝ => ENNReal.ofReal (y ^ (2 * k))) hf.aemeasurable]
  have hmap : (gaussianReal 0 1).map (fun y => Real.sqrt u * y) = gaussianReal 0 u := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt u.2]
  rw [← hmap, lintegral_map hf (by fun_prop), mG, ← lintegral_const_mul _ hf]
  congr 1; ext y
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg u)]

lemma norm_moment (u : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ ω, ENNReal.ofReal (‖B u ω‖ ^ (2 * k)) ∂Pr
      ≤ ENNReal.ofReal ((d : ℝ) ^ k * (u : ℝ) ^ k) * mG k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpt : ∀ ω, ENNReal.ofReal (‖B u ω‖ ^ (2 * (j + 1)))
      ≤ ENNReal.ofReal ((d : ℝ) ^ j) * ∑ i, ENNReal.ofReal (B u ω i ^ (2 * (j + 1))) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by rw [pow_mul]; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
    have := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => B u ω i ^ 2)
      (fun i _ => sq_nonneg _) j
    simpa [Finset.card_univ, ← pow_mul] using this
  have hmeas : ∀ i, Measurable fun ω => ENNReal.ofReal (B u ω i ^ (2 * (j + 1))) := by
    intro i
    have h1 : Measurable (B u) := hB.1 u
    have h2 : Measurable fun ω => B u ω i := (measurable_pi_apply i).comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp h1)
    fun_prop
  calc ∫⁻ ω, ENNReal.ofReal (‖B u ω‖ ^ (2 * (j + 1))) ∂Pr
      ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ j) * ∑ i, ENNReal.ofReal (B u ω i ^ (2 * (j + 1))) ∂Pr :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((d : ℝ) ^ j) * ∑ i, ∫⁻ ω, ENNReal.ofReal (B u ω i ^ (2 * (j + 1))) ∂Pr := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeas i),
          lintegral_finsetSum _ fun i _ => hmeas i]
    _ = ENNReal.ofReal ((d : ℝ) ^ j) * (d * (ENNReal.ofReal ((u : ℝ) ^ (j + 1)) * mG (j + 1))) := by
        simp only [coord_moment Pr B hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = ENNReal.ofReal ((d : ℝ) ^ (j + 1) * (u : ℝ) ^ (j + 1)) * mG (j + 1) := by
        rw [ENNReal.ofReal_mul (by positivity), pow_succ (d : ℝ),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ring

end brown

end A3


open GPhNGIDiffusion.EMError MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal RealInnerProductSpace

namespace A3

variable {d : ℕ}

noncomputable def cA (M : Model d) (k : ℕ) (x : E d) : ℝ :=
  2 ^ (2 * k - 1) * (‖M.drift x‖ ^ (2 * k) + ‖mvC M.σ‖ ^ (2 * k) * ((d : ℝ) ^ k * (mG k).toReal))

lemma cA_nonneg (M : Model d) (k : ℕ) (x : E d) : 0 ≤ cA M k x := by
  unfold cA; positivity

section brown

variable {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
  (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian Pr B) (M : Model d) (x : E d)

include hB

lemma B_joint : Measurable fun p : Ω × ℝ => B (Real.toNNReal p.2) p.1 := by
  have h := measurable_uncurry_of_continuous_of_measurable hB.2.1 hB.1
  exact h.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

lemma A_joint (k : ℕ) :
    Measurable fun p : Ω × ℝ => ENNReal.ofReal (Af M x (fun t => B t p.1) p.2 ^ (2 * k)) := by
  have h1 := B_joint Pr B hB
  have h2 : Measurable fun p : Ω × ℝ => mv M.σ (B (Real.toNNReal p.2) p.1) := by
    simp only [mv_eq]; exact (mvC M.σ).continuous.measurable.comp h1
  unfold Af
  fun_prop

lemma EA (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Af M x (fun t => B t ω) u ^ (2 * k)) ∂Pr
      ≤ ENNReal.ofReal (cA M k x * u ^ k) := by
  set G := ‖M.drift x‖
  set S := ‖mvC M.σ‖
  set c := (2 : ℝ) ^ (2 * k - 1)
  have hpt : ∀ ω, ENNReal.ofReal (Af M x (fun t => B t ω) u ^ (2 * k))
      ≤ ENNReal.ofReal (c * (u ^ (2 * k) * G ^ (2 * k)))
        + ENNReal.ofReal (c * S ^ (2 * k)) * ENNReal.ofReal (‖B (Real.toNNReal u) ω‖ ^ (2 * k)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold Af
    have h1 := add_pow_le (mul_nonneg hu0 (norm_nonneg (M.drift x)))
      (norm_nonneg (mv M.σ (B (Real.toNNReal u) ω))) (2 * k)
    have h2 : ‖mv M.σ (B (Real.toNNReal u) ω)‖ ^ (2 * k) ≤ S ^ (2 * k) * ‖B (Real.toNNReal u) ω‖ ^ (2 * k) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_mv_le _ _) _
    have hc : 0 ≤ c := by positivity
    calc (u * G + ‖mv M.σ (B (Real.toNNReal u) ω)‖) ^ (2 * k)
        ≤ c * ((u * G) ^ (2 * k) + ‖mv M.σ (B (Real.toNNReal u) ω)‖ ^ (2 * k)) := h1
      _ ≤ c * ((u * G) ^ (2 * k) + S ^ (2 * k) * ‖B (Real.toNNReal u) ω‖ ^ (2 * k)) := by gcongr
      _ = c * (u ^ (2 * k) * G ^ (2 * k)) + c * S ^ (2 * k) * ‖B (Real.toNNReal u) ω‖ ^ (2 * k) := by
          ring
  have hBm : Measurable fun ω => ENNReal.ofReal (‖B (Real.toNNReal u) ω‖ ^ (2 * k)) := by
    have := hB.1 (Real.toNNReal u); fun_prop
  have hnm := norm_moment Pr B hB (Real.toNNReal u) k hk
  rw [Real.coe_toNNReal u hu0] at hnm
  calc ∫⁻ ω, ENNReal.ofReal (Af M x (fun t => B t ω) u ^ (2 * k)) ∂Pr
      ≤ ∫⁻ ω, (ENNReal.ofReal (c * (u ^ (2 * k) * G ^ (2 * k)))
        + ENNReal.ofReal (c * S ^ (2 * k)) * ENNReal.ofReal (‖B (Real.toNNReal u) ω‖ ^ (2 * k))) ∂Pr :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c * (u ^ (2 * k) * G ^ (2 * k)))
        + ENNReal.ofReal (c * S ^ (2 * k)) * ∫⁻ ω, ENNReal.ofReal (‖B (Real.toNNReal u) ω‖ ^ (2 * k)) ∂Pr := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hBm]
    _ ≤ ENNReal.ofReal (c * (u ^ (2 * k) * G ^ (2 * k)))
        + ENNReal.ofReal (c * S ^ (2 * k)) * (ENNReal.ofReal ((d : ℝ) ^ k * u ^ k) * mG k) := by
        gcongr
    _ = ENNReal.ofReal (c * (u ^ (2 * k) * G ^ (2 * k))
        + c * S ^ (2 * k) * ((d : ℝ) ^ k * u ^ k) * (mG k).toReal) := by
        rw [← ofReal_mG k, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc (c * S ^ (2 * k)),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    _ ≤ ENNReal.ofReal (cA M k x * u ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        have hu2 : u ^ (2 * k) ≤ u ^ k := pow_le_pow_of_le_one hu0 hu1 (by omega)
        have hm : 0 ≤ (mG k).toReal := ENNReal.toReal_nonneg
        unfold cA
        have : c * (u ^ (2 * k) * G ^ (2 * k)) ≤ c * (u ^ k * G ^ (2 * k)) := by gcongr
        nlinarith [show c * S ^ (2 * k) * ((d : ℝ) ^ k * u ^ k) * (mG k).toReal
          = c * (S ^ (2 * k) * ((d : ℝ) ^ k * (mG k).toReal)) * u ^ k by ring]

lemma EJ (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * k)) ∂Pr
      ≤ ENNReal.ofReal (cA M k x * s ^ (k + 1)) := by
  have hconv : ∀ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * k))
      = ∫⁻ u in Ioc 0 s, ENNReal.ofReal (Af M x (fun t => B t ω) u ^ (2 * k)) := by
    intro ω
    have hc : Continuous fun u => Af M x (fun t => B t ω) u ^ (2 * k) :=
      (Af_cont M x _ (hB.2.1 ω)).pow _
    rw [intervalIntegral.integral_of_le hs0, ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        pow_nonneg (Af_nonneg M x _ hu.1.le) _)]
  simp_rw [hconv]
  rw [lintegral_lintegral_swap ((A_joint Pr B hB M x k).aemeasurable)]
  calc ∫⁻ u in Ioc 0 s, ∫⁻ ω, ENNReal.ofReal (Af M x (fun t => B t ω) u ^ (2 * k)) ∂Pr
      ≤ ∫⁻ u in Ioc 0 s, ENNReal.ofReal (cA M k x * s ^ k) := by
        apply setLIntegral_mono measurable_const
        intro u hu
        refine (EA Pr B hB M x k hk u hu.1.le (hu.2.trans hs1)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 _) (cA_nonneg M k x)
    _ = ENNReal.ofReal (cA M k x * s ^ (k + 1)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by
          exact mul_nonneg (cA_nonneg M k x) (pow_nonneg hs0 _))]
        congr 1; ring

end brown

end A3


open GPhNGIDiffusion.EMError MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal RealInnerProductSpace

namespace A3

variable {d : ℕ}

lemma cA_le (M : Model d) (V : E d → ℝ) (a : ℝ) (ha : 0 < a) (hVlow : ∀ y, a * ‖y‖ ^ 2 ≤ V y)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ y z : E d, ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖)
    (k : ℕ) : ∃ C0 > 0, ∀ x, cA M k x ≤ C0 * (1 + V x ^ k) := by
  set c : ℝ := 2 ^ (2 * k - 1)
  set T : ℝ := ‖mvC M.σ‖ ^ (2 * k) * ((d : ℝ) ^ k * (mG k).toReal)
  set g0 := ‖M.drift 0‖
  have hc : 0 ≤ c := by positivity
  have hT : 0 ≤ T := by positivity
  refine ⟨c * (c * g0 ^ (2 * k) + T + c * L ^ (2 * k) / a ^ k) + 1, by positivity, fun x => ?_⟩
  have hV0 : 0 ≤ V x := le_trans (by positivity) (hVlow x)
  have hgx : ‖M.drift x‖ ≤ g0 + L * ‖x‖ := by
    have := hLip x 0
    rw [sub_zero] at this
    linarith [norm_sub_norm_le (M.drift x) (M.drift 0)]
  have hx : ‖x‖ ^ 2 ≤ V x / a := by rw [le_div_iff₀ ha]; linarith [hVlow x]
  have hxk : (‖x‖ ^ 2) ^ k ≤ (V x / a) ^ k := pow_le_pow_left₀ (by positivity) hx k
  have hg : ‖M.drift x‖ ^ (2 * k) ≤ c * (g0 ^ (2 * k) + L ^ (2 * k) * (V x ^ k / a ^ k)) := by
    calc ‖M.drift x‖ ^ (2 * k) ≤ (g0 + L * ‖x‖) ^ (2 * k) :=
          pow_le_pow_left₀ (norm_nonneg _) hgx _
      _ ≤ c * (g0 ^ (2 * k) + (L * ‖x‖) ^ (2 * k)) := add_pow_le (norm_nonneg _) (by positivity) _
      _ ≤ c * (g0 ^ (2 * k) + L ^ (2 * k) * (V x ^ k / a ^ k)) := by
          gcongr
          have h' : ‖x‖ ^ (2 * k) ≤ V x ^ k / a ^ k := by rw [pow_mul, ← div_pow]; exact hxk
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h' (by positivity)
  have hVk : 0 ≤ V x ^ k := pow_nonneg hV0 k
  unfold cA
  change c * (‖M.drift x‖ ^ (2 * k) + T) ≤ _
  have e1 : c * (c * (g0 ^ (2 * k) + L ^ (2 * k) * (V x ^ k / a ^ k)) + T)
      = c * (c * g0 ^ (2 * k) + T) + c * (c * L ^ (2 * k) / a ^ k) * V x ^ k := by
    field_simp
    ring
  have h1 : c * (‖M.drift x‖ ^ (2 * k) + T)
      ≤ c * (c * (g0 ^ (2 * k) + L ^ (2 * k) * (V x ^ k / a ^ k)) + T) := by gcongr
  have hA : 0 ≤ c * (c * g0 ^ (2 * k) + T) := by positivity
  have hB' : 0 ≤ c * (c * L ^ (2 * k) / a ^ k) := by positivity
  nlinarith

theorem lemma_A_3_main (M : Model d) (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ)
    (hV : IsLyapunovFn M V c₁ c₁') (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ Ct : ℝ, 0 < Ct ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (B X : ℝ≥0 → Ω → EthierKurtz.SDEState d) (x : EthierKurtz.SDEState d),
        EthierKurtz.IsStandardBrownian Pr B → SolvesAdditiveSDE M.drift M.σ B X x →
        (∀ s : ℝ≥0, s < 1 →
          ∫⁻ ω, ‖X s ω - x‖ₑ ^ (2 * ℓ) ∂Pr ≤
            ENNReal.ofReal (Ct * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ)) ∧
        (∀ η : ℝ≥0, η < 1 →
          ∫⁻ ω, ‖X η ω - (x + (η : ℝ) • M.drift x + mv M.σ (B η ω - B 0 ω))‖ₑ ^ (2 * ℓ) ∂Pr ≤
            ENNReal.ofReal (Ct * (1 + V x ^ ℓ) * (η : ℝ) ^ (3 * ℓ))) := by
  obtain ⟨-, hV0, ⟨a, A0, B0', ha, -, -, hab⟩, -⟩ := hV
  obtain ⟨L, hL, hLip⟩ := drift_lip M
  obtain ⟨n, hn⟩ : ∃ n, 2 * ℓ = n + 1 := ⟨2 * ℓ - 1, by omega⟩
  set K := L * Real.exp L with hK
  obtain ⟨C0, hC0, hcA⟩ := cA_le M V a ha (fun y => (hab y).1) L hL hLip ℓ
  refine ⟨2 ^ n * (1 + K ^ (2 * ℓ)) * C0 * (1 + L ^ (2 * ℓ)), by positivity, ?_⟩
  intro Ω _ Pr _ B X x hB hSol
  have hXc : ∀ ω, Continuous fun t => X t ω := hSol.1
  have hBc : ∀ ω, Continuous fun t => B t ω := hB.2.1
  have hX : ∀ ω (t : ℝ≥0), X t ω = x + (∫ s in (0 : ℝ)..(t : ℝ), M.drift (X (Real.toNNReal s) ω))
      + mv M.σ (B t ω) := hSol.2
  have henorm : ∀ v : E d, ‖v‖ₑ ^ (2 * ℓ) = ENNReal.ofReal (‖v‖ ^ (2 * ℓ)) := by
    intro v; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hVl : 0 ≤ V x ^ ℓ := pow_nonneg (hV0 x) ℓ
  have hcAx := hcA x
  have hcA0 := cA_nonneg M ℓ x
  constructor
  · intro s hs
    have hs0 : (0 : ℝ) ≤ s := s.2
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs.le
    have hpt : ∀ ω, ‖X s ω - x‖ₑ ^ (2 * ℓ) ≤ ENNReal.ofReal (2 ^ n) *
        (ENNReal.ofReal (Af M x (fun t => B t ω) s ^ (2 * ℓ)) + ENNReal.ofReal (K ^ (2 * ℓ)) *
          ENNReal.ofReal (∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * ℓ))) := by
      intro ω
      have hp := path_pow M L hL hLip x (fun t => X t ω) (fun t => B t ω) (hXc ω) (hBc ω) (hX ω)
        s hs0 hs1 n
      rw [Real.toNNReal_coe] at hp
      have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * ℓ) :=
        intervalIntegral.integral_nonneg hs0 fun u hu => pow_nonneg (Af_nonneg M x _ hu.1) _
      have hA0 : 0 ≤ Af M x (fun t => B t ω) s ^ (2 * ℓ) := pow_nonneg (Af_nonneg M x _ hs0) _
      have hK0 : (0 : ℝ) ≤ K ^ (2 * ℓ) := by positivity
      rw [henorm, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add hA0 (mul_nonneg hK0 hJ0),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [hn]; exact hp
    have hAm : Measurable fun ω => ENNReal.ofReal (Af M x (fun t => B t ω) s ^ (2 * ℓ)) :=
      (A_joint Pr B hB M x ℓ).comp (measurable_id.prodMk measurable_const)
    calc ∫⁻ ω, ‖X s ω - x‖ₑ ^ (2 * ℓ) ∂Pr
        ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ n) *
          (ENNReal.ofReal (Af M x (fun t => B t ω) s ^ (2 * ℓ)) + ENNReal.ofReal (K ^ (2 * ℓ)) *
            ENNReal.ofReal (∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * ℓ))) ∂Pr :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ n) *
          (∫⁻ ω, ENNReal.ofReal (Af M x (fun t => B t ω) s ^ (2 * ℓ)) ∂Pr
            + ENNReal.ofReal (K ^ (2 * ℓ)) *
              ∫⁻ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..s, Af M x (fun t => B t ω) u ^ (2 * ℓ)) ∂Pr) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hAm,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (cA M ℓ x * (s : ℝ) ^ ℓ)
            + ENNReal.ofReal (K ^ (2 * ℓ)) * ENNReal.ofReal (cA M ℓ x * (s : ℝ) ^ (ℓ + 1))) := by
          gcongr
          · exact EA Pr B hB M x ℓ hℓ s hs0 hs1
          · exact EJ Pr B hB M x ℓ hℓ s hs0 hs1
      _ = ENNReal.ofReal (2 ^ n * (cA M ℓ x * (s : ℝ) ^ ℓ
            + K ^ (2 * ℓ) * (cA M ℓ x * (s : ℝ) ^ (ℓ + 1)))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hsl : (s : ℝ) ^ (ℓ + 1) ≤ (s : ℝ) ^ ℓ := pow_le_pow_of_le_one hs0 hs1 (by omega)
          have hsl0 : 0 ≤ (s : ℝ) ^ ℓ := pow_nonneg hs0 _
          have hK0 : 0 ≤ K ^ (2 * ℓ) := by positivity
          have hL0 : 0 ≤ L ^ (2 * ℓ) := by positivity
          have h1 : K ^ (2 * ℓ) * (cA M ℓ x * (s : ℝ) ^ (ℓ + 1))
              ≤ K ^ (2 * ℓ) * (cA M ℓ x * (s : ℝ) ^ ℓ) := by gcongr
          have h2 : cA M ℓ x * (s : ℝ) ^ ℓ ≤ C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right hcAx hsl0
          have h3 : 0 ≤ C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ := by positivity
          have h4 : (2 : ℝ) ^ n * (cA M ℓ x * (s : ℝ) ^ ℓ + K ^ (2 * ℓ) * (cA M ℓ x * (s : ℝ) ^ (ℓ + 1)))
              ≤ 2 ^ n * (1 + K ^ (2 * ℓ)) * (C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ) := by
            have : cA M ℓ x * (s : ℝ) ^ ℓ + K ^ (2 * ℓ) * (cA M ℓ x * (s : ℝ) ^ (ℓ + 1))
                ≤ (1 + K ^ (2 * ℓ)) * (C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ) := by
              nlinarith [mul_le_mul_of_nonneg_left h2 hK0]
            calc _ ≤ (2 : ℝ) ^ n * ((1 + K ^ (2 * ℓ)) * (C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ)) := by
                  gcongr
              _ = _ := by ring
          calc _ ≤ _ := h4
            _ ≤ 2 ^ n * (1 + K ^ (2 * ℓ)) * (C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ) * (1 + L ^ (2 * ℓ)) := by
                have : 0 ≤ 2 ^ n * (1 + K ^ (2 * ℓ)) * (C0 * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ) := by
                  positivity
                nlinarith
            _ = _ := by ring
  · intro η hη
    have hη0 : (0 : ℝ) ≤ η := η.2
    have hη1 : (η : ℝ) ≤ 1 := by exact_mod_cast hη.le
    have hB0 : ∀ᵐ ω ∂Pr, B 0 ω = 0 := by
      have : ∀ i, ∀ᵐ ω ∂Pr, B 0 ω i = 0 := fun i =>
        (hB.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
      filter_upwards [ae_all_iff.2 this] with ω hω
      ext i; simpa using hω i
    set c2 : ℝ := L ^ (2 * ℓ) * (η : ℝ) ^ n * (2 ^ n * (1 + K ^ (2 * ℓ)))
    have hc2 : 0 ≤ c2 := by positivity
    have hpt : ∀ᵐ ω ∂Pr, ‖X η ω - (x + (η : ℝ) • M.drift x + mv M.σ (B η ω - B 0 ω))‖ₑ ^ (2 * ℓ)
        ≤ ENNReal.ofReal c2 *
          ENNReal.ofReal (∫ u in (0 : ℝ)..η, Af M x (fun t => B t ω) u ^ (2 * ℓ)) := by
      filter_upwards [hB0] with ω hω
      have hp := path_em M L hL hLip x (fun t => X t ω) (fun t => B t ω) (hXc ω) (hBc ω) (hX ω)
        hω η hη1 n
      rw [henorm, ← ENNReal.ofReal_mul hc2]
      apply ENNReal.ofReal_le_ofReal
      simp only [c2]; rw [hn]; exact hp
    calc ∫⁻ ω, ‖X η ω - (x + (η : ℝ) • M.drift x + mv M.σ (B η ω - B 0 ω))‖ₑ ^ (2 * ℓ) ∂Pr
        ≤ ∫⁻ ω, ENNReal.ofReal c2 *
          ENNReal.ofReal (∫ u in (0 : ℝ)..η, Af M x (fun t => B t ω) u ^ (2 * ℓ)) ∂Pr :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal c2 *
          ∫⁻ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..η, Af M x (fun t => B t ω) u ^ (2 * ℓ)) ∂Pr :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c2 * ENNReal.ofReal (cA M ℓ x * (η : ℝ) ^ (ℓ + 1)) := by
          gcongr; exact EJ Pr B hB M x ℓ hℓ η hη0 hη1
      _ = ENNReal.ofReal (c2 * (cA M ℓ x * (η : ℝ) ^ (ℓ + 1))) :=
          (ENNReal.ofReal_mul hc2).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hpow : (η : ℝ) ^ n * (η : ℝ) ^ (ℓ + 1) = (η : ℝ) ^ (3 * ℓ) := by
            rw [← pow_add]; congr 1; omega
          have hη3 : 0 ≤ (η : ℝ) ^ (3 * ℓ) := pow_nonneg hη0 _
          have e : c2 * (cA M ℓ x * (η : ℝ) ^ (ℓ + 1))
              = L ^ (2 * ℓ) * (2 ^ n * (1 + K ^ (2 * ℓ))) * cA M ℓ x * (η : ℝ) ^ (3 * ℓ) := by
            simp only [c2]; rw [← hpow]; ring
          rw [e]
          have hP : 0 ≤ L ^ (2 * ℓ) * (2 ^ n * (1 + K ^ (2 * ℓ))) := by positivity
          have h1 : L ^ (2 * ℓ) * (2 ^ n * (1 + K ^ (2 * ℓ))) * cA M ℓ x * (η : ℝ) ^ (3 * ℓ)
              ≤ L ^ (2 * ℓ) * (2 ^ n * (1 + K ^ (2 * ℓ))) * (C0 * (1 + V x ^ ℓ)) * (η : ℝ) ^ (3 * ℓ) := by
            gcongr
          have h2 : 0 ≤ (2 ^ n * (1 + K ^ (2 * ℓ))) * (C0 * (1 + V x ^ ℓ)) * (η : ℝ) ^ (3 * ℓ) := by
            positivity
          calc _ ≤ _ := h1
            _ ≤ (2 ^ n * (1 + K ^ (2 * ℓ))) * (C0 * (1 + V x ^ ℓ)) * (η : ℝ) ^ (3 * ℓ)
                * (1 + L ^ (2 * ℓ)) := by nlinarith
            _ = _ := by ring

end A3


open GPhNGIDiffusion.EMError MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} (M : Model d)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ Ct : ℝ, 0 < Ct ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (B X : ℝ≥0 → Ω → EthierKurtz.SDEState d) (x : EthierKurtz.SDEState d),
        EthierKurtz.IsStandardBrownian Pr B → SolvesAdditiveSDE M.drift M.σ B X x →
        (∀ s : ℝ≥0, s < 1 →
          ∫⁻ ω, ‖X s ω - x‖ₑ ^ (2 * ℓ) ∂Pr ≤
            ENNReal.ofReal (Ct * (1 + V x ^ ℓ) * (s : ℝ) ^ ℓ)) ∧
        (∀ η : ℝ≥0, η < 1 →
          ∫⁻ ω, ‖X η ω - (x + (η : ℝ) • M.drift x + mv M.σ (B η ω - B 0 ω))‖ₑ ^ (2 * ℓ) ∂Pr ≤
            ENNReal.ofReal (Ct * (1 + V x ^ ℓ) * (η : ℝ) ^ (3 * ℓ))) :=
  A3.lemma_A_3_main M V c₁ c₁' hV ℓ hℓ
