-- Prove2me | solution 1 for RenyiNonaddAllP.corollary_IV_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:30:29.786455+00:00
-- url     : https://prove2.me/submissions/fe9fbf03-cb33-4dd2-9470-18b61339dcd8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate
import Theorems.hex_d1.hex_7a.Thm_RenyiNonaddAllP_theorem_IV_1

open RenyiNonaddAllP
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

namespace CIV2

/-- Second-order Taylor bound from `C²` regularity. -/
lemma taylor2 (F : ℝ → ℝ) (hF : ContDiffAt ℝ 2 F 0) (A : ℝ) (hA : HasDerivAt F A 0) :
    (fun x => F x - F 0 - A * x) =O[𝓝 0] (fun x => x ^ 2) := by
  have h12 : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by norm_num
  have hF' : ContDiffAt ℝ ((1 : ℕ) + 1) F 0 := by rw [h12]; exact hF
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'c⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hF'
  set D : ℝ → ℝ := fun y => f' y 1 with hD
  have hderiv : ∀ y ∈ u, HasDerivAt F (D y) y := fun y hy => (hf' y hy).hasDerivAt
  have hD0 : D 0 = A := (hderiv 0 (mem_of_mem_nhds hu)).unique hA
  have hDd : DifferentiableAt ℝ D 0 := by
    have h1 : DifferentiableAt ℝ f' 0 := hf'c.differentiableAt (by norm_num)
    exact (h1.clm_apply (differentiableAt_const (1 : ℝ)))
  have hO := hDd.hasDerivAt.isBigO_sub
  obtain ⟨C, hC0, hCw⟩ := hO.exists_pos
  have hC := hCw.bound
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ u ∧ ‖D y - D 0‖ ≤ C * ‖y - 0‖ :=
    (Filter.eventually_of_mem hu (fun y hy => hy)).and hC
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
  have hseg : Set.uIcc 0 x ⊆ Metric.ball 0 ε := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx ⊢
    rw [Set.mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1]; rw [abs_of_nonneg (le_trans h1 h2)] at hx; linarith
    · rw [abs_of_nonpos h2]; rw [abs_of_nonpos (le_trans h1 h2)] at hx; linarith
  have hg : ∀ y ∈ Set.uIcc 0 x, HasDerivWithinAt (fun y => F y - A * y) (D y - A) (Set.uIcc 0 x) y := by
    intro y hy
    have h := ((hderiv y (hball y (hseg hy)).1).sub ((hasDerivAt_id' y).const_mul A))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ y ∈ Set.uIcc 0 x, ‖D y - A‖ ≤ C * ‖x‖ := by
    intro y hy
    have h1 := (hball y (hseg hy)).2
    rw [hD0, sub_zero] at h1
    have h2 : ‖y‖ ≤ ‖x‖ := by
      rw [Set.mem_uIcc] at hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_nonneg h3, abs_of_nonneg (le_trans h3 h4)]; exact h4
      · rw [abs_of_nonpos h4, abs_of_nonpos (le_trans h3 h4)]; linarith
    calc ‖D y - A‖ ≤ C * ‖y‖ := h1
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left h2 hC0.le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have e1 : F x - F 0 - A * x = (F x - A * x) - (F 0 - A * 0) := by ring
  rw [e1]
  calc ‖(F x - A * x) - (F 0 - A * 0)‖ ≤ C * ‖x‖ * ‖x - 0‖ := this
    _ = C * ‖x ^ 2‖ := by rw [sub_zero, norm_pow, sq, mul_assoc]

noncomputable def ρf (t x : ℝ) : ℝ := (1 - t) / (t - 2 * t * x + x ^ 2)
noncomputable def uf (t x : ℝ) : ℝ := 1 + ρf t x * (1 - x)
noncomputable def wf (t x : ℝ) : ℝ := 1 - x * ρf t x
noncomputable def Gf (p t x : ℝ) : ℝ := x * uf t x ^ p + (1 - x) * wf t x ^ p
noncomputable def F1f (t x : ℝ) : ℝ :=
  x * (uf t x * Real.log (uf t x)) + (1 - x) * (wf t x * Real.log (wf t x))

section analytic

variable {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
include ht0

omit ht0 in
lemma ρf_zero' : ρf t 0 = (1 - t) / t := by simp [ρf]

lemma ρf_zero : ρf t 0 = (1 - t) / t := by simp [ρf]

lemma uf_zero : uf t 0 = 1 / t := by
  simp only [uf, ρf_zero ht0]; field_simp; ring

omit ht0 in
lemma wf_zero : wf t 0 = 1 := by simp [wf]

lemma ρf_cd : ContDiffAt ℝ 2 (ρf t) 0 := by
  unfold ρf
  exact contDiffAt_const.div (by fun_prop) (by simp; exact ht0.ne')

lemma uf_cd : ContDiffAt ℝ 2 (uf t) 0 := by
  have := ρf_cd ht0
  unfold uf
  exact contDiffAt_const.add (this.mul (by fun_prop))

lemma wf_cd : ContDiffAt ℝ 2 (wf t) 0 := by
  have := ρf_cd ht0
  unfold wf
  exact contDiffAt_const.sub (contDiffAt_id.mul this)

lemma uf_hd : ∃ u', HasDerivAt (uf t) u' 0 := by
  have hρ := ((ρf_cd ht0).differentiableAt (by norm_num)).hasDerivAt
  exact ⟨_, (hρ.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)))).const_add 1⟩

lemma wf_hd : HasDerivAt (wf t) (-((1 - t) / t)) 0 := by
  have hρ := ((ρf_cd ht0).differentiableAt (by norm_num)).hasDerivAt
  have h : HasDerivAt (wf t) _ 0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).mul hρ)
  rw [ρf_zero ht0] at h
  exact h.congr_deriv (by ring)

lemma Gf_zero (p : ℝ) : Gf p t 0 = 1 := by
  simp [Gf, wf_zero]

lemma logG_cd (p : ℝ) : ContDiffAt ℝ 2 (fun x => Real.log (Gf p t x)) 0 := by
  have hu : uf t 0 ≠ 0 := by rw [uf_zero ht0]; positivity
  have hw : wf t 0 ≠ 0 := by rw [wf_zero]; norm_num
  have hG : ContDiffAt ℝ 2 (Gf p t) 0 := by
    unfold Gf
    exact (contDiffAt_id.mul ((uf_cd ht0).rpow_const_of_ne hu)).add
      ((contDiffAt_const.sub contDiffAt_id).mul ((wf_cd ht0).rpow_const_of_ne hw))
  exact hG.log (by rw [Gf_zero ht0]; norm_num)

lemma logG_hd (p : ℝ) : HasDerivAt (fun x => Real.log (Gf p t x))
    (t ^ (-p) - 1 - p * (t⁻¹ - 1)) 0 := by
  have hu : uf t 0 ≠ 0 := by rw [uf_zero ht0]; positivity
  have hw : wf t 0 ≠ 0 := by rw [wf_zero]; norm_num
  obtain ⟨u', hu'⟩ := uf_hd ht0
  have hup := hu'.rpow_const (p := p) (Or.inl hu)
  have hwp := (wf_hd ht0).rpow_const (p := p) (Or.inl hw)
  have hG := ((hasDerivAt_id' (0 : ℝ)).mul hup).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))).mul hwp)
  have hG' : HasDerivAt (Gf p t) _ 0 := hG
  have hL := hG'.log (by rw [Gf_zero ht0]; norm_num)
  refine hL.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  rw [Gf_zero ht0, uf_zero ht0, wf_zero]
  simp only [Real.one_rpow, mul_one, div_one, zero_mul, add_zero, one_mul, sub_zero]
  rw [Real.rpow_neg ht0.le, one_div, Real.inv_rpow ht0.le]
  field_simp
  ring

lemma F1_cd : ContDiffAt ℝ 2 (F1f t) 0 := by
  have hu : uf t 0 ≠ 0 := by rw [uf_zero ht0]; positivity
  have hw : wf t 0 ≠ 0 := by rw [wf_zero]; norm_num
  unfold F1f
  exact (contDiffAt_id.mul ((uf_cd ht0).mul ((uf_cd ht0).log hu))).add
    ((contDiffAt_const.sub contDiffAt_id).mul ((wf_cd ht0).mul ((wf_cd ht0).log hw)))

lemma F1_zero : F1f t 0 = 0 := by simp [F1f, wf_zero]

lemma F1_hd : HasDerivAt (F1f t) (t⁻¹ * Real.log t⁻¹ - t⁻¹ + 1) 0 := by
  have hu : uf t 0 ≠ 0 := by rw [uf_zero ht0]; positivity
  have hw : wf t 0 ≠ 0 := by rw [wf_zero]; norm_num
  obtain ⟨u', hu'⟩ := uf_hd ht0
  have hwd := wf_hd ht0
  have h1 := hu'.mul (hu'.log hu)
  have h2 := hwd.mul (hwd.log hw)
  have hF := ((hasDerivAt_id' (0 : ℝ)).mul h1).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))).mul h2)
  have hF' : HasDerivAt (F1f t) _ 0 := hF
  refine hF'.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  rw [uf_zero ht0, wf_zero]
  simp only [Real.log_one, mul_zero, zero_mul, add_zero, one_mul, div_one, mul_one, zero_add,
    sub_zero]
  rw [one_div]
  field_simp
  ring

end analytic

section identity

variable {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t)
include hk ht0 hkt

lemma D_pos : 0 < (k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1 := by
  have hK : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  nlinarith [mul_pos (show (0 : ℝ) < (k : ℝ) ^ 2 by positivity) ht0]

lemma rkt_eq : rkt k t = ((k : ℝ) ^ 2)⁻¹ * ρf t ((k : ℝ) ^ 2)⁻¹ := by
  have hD := D_pos hk ht0 hkt
  have hK : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  unfold rkt ρf
  have h2 : t - 2 * t * ((k : ℝ) ^ 2)⁻¹ + (((k : ℝ) ^ 2)⁻¹) ^ 2 =
      ((k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1) / (k : ℝ) ^ 4 := by
    field_simp
  rw [h2]
  field_simp

lemma rkt_lt_one : rkt k t < 1 := by
  have hD := D_pos hk ht0 hkt
  unfold rkt
  rw [div_lt_one hD]
  have hK : (1 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  nlinarith

lemma rkt_pos (ht1 : t < 1) : 0 < rkt k t := by
  have hD := D_pos hk ht0 hkt
  unfold rkt
  have : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  apply div_pos _ hD
  nlinarith

lemma betaB_eq : betaB k t = ((k : ℝ) ^ 2)⁻¹ * wf t ((k : ℝ) ^ 2)⁻¹ := by
  unfold betaB wf
  rw [← rkt_eq hk ht0 hkt]
  ring

lemma alphaB_eq : alphaB k t = ((k : ℝ) ^ 2)⁻¹ * uf t ((k : ℝ) ^ 2)⁻¹ := by
  have hK : (k : ℝ) ^ 2 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have h1 := rkt_eq hk ht0 hkt
  unfold alphaB uf
  rw [betaB_eq hk ht0 hkt, h1]
  unfold wf
  field_simp
  ring

lemma wf_pos : 0 < wf t ((k : ℝ) ^ 2)⁻¹ := by
  have := rkt_lt_one hk ht0 hkt
  rw [rkt_eq hk ht0 hkt] at this
  unfold wf
  linarith

lemma uf_pos (ht1 : t < 1) : 0 < uf t ((k : ℝ) ^ 2)⁻¹ := by
  have h1 := rkt_pos hk ht0 hkt ht1
  have h2 := wf_pos hk ht0 hkt
  have hx : ((k : ℝ) ^ 2)⁻¹ * ρf t ((k : ℝ) ^ 2)⁻¹ > 0 := by rw [← rkt_eq hk ht0 hkt]; exact h1
  have hK : (0 : ℝ) < ((k : ℝ) ^ 2)⁻¹ := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hρ : 0 < ρf t ((k : ℝ) ^ 2)⁻¹ := by
    by_contra h
    push Not at h
    nlinarith
  have hx1 : ((k : ℝ) ^ 2)⁻¹ < 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [inv_lt_one₀ (by positivity)]
    nlinarith
  unfold uf
  nlinarith

lemma sum_lamBell (f : ℝ → ℝ) :
    ((lamBell k t).map f).sum = f (alphaB k t) + ((k : ℝ) ^ 2 - 1) * f (betaB k t) := by
  unfold lamBell
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul]
  congr 2
  have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub this]
  ring

lemma renyi_eq (p : ℝ) (hp : p ≠ 1) (ht1 : t < 1) :
    renyiM p (lamBell k t) =
      2 * Real.log k + Real.log (Gf p t ((k : ℝ) ^ 2)⁻¹) / (1 - p) := by
  have hu := uf_pos hk ht0 hkt ht1
  have hw := wf_pos hk ht0 hkt
  set x := ((k : ℝ) ^ 2)⁻¹ with hxdef
  have hK2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hx : 0 < x := by rw [hxdef]; positivity
  have hKx : (k : ℝ) ^ 2 * x = 1 := by rw [hxdef]; field_simp
  unfold renyiM
  rw [if_neg hp, sum_lamBell hk ht0 hkt, alphaB_eq hk ht0 hkt, betaB_eq hk ht0 hkt]
  rw [← hxdef, Real.mul_rpow hx.le hu.le, Real.mul_rpow hx.le hw.le]
  have hG : 0 < Gf p t x := by
    unfold Gf
    have h1 : 0 < x * uf t x ^ p := by positivity
    have hx1 : x < 1 := by
      rw [hxdef, inv_lt_one₀ hK2]
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 : 0 ≤ (1 - x) * wf t x ^ p := by
      apply mul_nonneg (by linarith); positivity
    linarith
  have hsum : x ^ p * uf t x ^ p + ((k : ℝ) ^ 2 - 1) * (x ^ p * wf t x ^ p) =
      x ^ p * (k : ℝ) ^ 2 * Gf p t x := by
    unfold Gf
    have : (k : ℝ) ^ 2 * (x * uf t x ^ p + (1 - x) * wf t x ^ p) =
        uf t x ^ p + ((k : ℝ) ^ 2 - 1) * wf t x ^ p := by
      have e : (k : ℝ) ^ 2 * (1 - x) = (k : ℝ) ^ 2 - 1 := by rw [mul_sub, hKx]; ring
      calc (k : ℝ) ^ 2 * (x * uf t x ^ p + (1 - x) * wf t x ^ p)
          = ((k : ℝ) ^ 2 * x) * uf t x ^ p + ((k : ℝ) ^ 2 * (1 - x)) * wf t x ^ p := by ring
        _ = uf t x ^ p + ((k : ℝ) ^ 2 - 1) * wf t x ^ p := by rw [hKx, e, one_mul]
    rw [mul_assoc, this]
    ring
  rw [hsum]
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [Real.log_mul (by positivity) hG.ne', Real.log_mul hxp.ne' hK2.ne', Real.log_rpow hx]
  have hlogx : Real.log x = -(2 * Real.log k) := by
    rw [hxdef, Real.log_inv, Real.log_pow]; push_cast; ring
  have hlogK : Real.log ((k : ℝ) ^ 2) = 2 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  rw [hlogx, hlogK]
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  field_simp
  ring

lemma renyi_eq_one (ht1 : t < 1) :
    renyiM 1 (lamBell k t) = 2 * Real.log k - F1f t ((k : ℝ) ^ 2)⁻¹ := by
  have hu := uf_pos hk ht0 hkt ht1
  have hw := wf_pos hk ht0 hkt
  set x := ((k : ℝ) ^ 2)⁻¹ with hxdef
  have hK2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hx : 0 < x := by rw [hxdef]; positivity
  have hKx : (k : ℝ) ^ 2 * x = 1 := by rw [hxdef]; field_simp
  unfold renyiM
  rw [if_pos rfl, sum_lamBell hk ht0 hkt, alphaB_eq hk ht0 hkt, betaB_eq hk ht0 hkt, ← hxdef]
  simp only [Real.negMulLog]
  rw [Real.log_mul hx.ne' hu.ne', Real.log_mul hx.ne' hw.ne']
  have hlogx : Real.log x = -(2 * Real.log k) := by
    rw [hxdef, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hlogx]
  have e : ((k : ℝ) ^ 2 - 1) * x = 1 - x := by rw [sub_mul, hKx]; ring
  have huw : x * uf t x + (1 - x) * wf t x = 1 := by unfold uf wf; ring
  unfold F1f
  have : -(x * uf t x) * (-(2 * Real.log k) + Real.log (uf t x)) +
      ((k : ℝ) ^ 2 - 1) * (-(x * wf t x) * (-(2 * Real.log k) + Real.log (wf t x))) =
      2 * Real.log k * (x * uf t x + (((k : ℝ) ^ 2 - 1) * x) * wf t x) -
        (x * (uf t x * Real.log (uf t x)) + (((k : ℝ) ^ 2 - 1) * x) * (wf t x * Real.log (wf t x))) := by
    ring
  rw [this, e, huw]
  ring

end identity

lemma part44 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (p : ℝ) (hp : 0 < p) :
    (fun k : ℕ => renyiM p (lamBell k t) - (2 * Real.log (k : ℝ) - Ap p t / (k : ℝ) ^ 2))
      =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-4 : ℝ)) := by
  have hsq : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hev : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 1 < (k : ℝ) ^ 2 * t :=
    (eventually_ge_atTop 2).and ((hsq.atTop_mul_const ht0).eventually_gt_atTop 1)
  have hg : (fun k : ℕ => (((k : ℝ) ^ 2)⁻¹) ^ 2) =ᶠ[atTop] (fun k : ℕ => (k : ℝ) ^ (-4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.rpow_neg hk0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  by_cases hp1 : p = 1
  · subst hp1
    have hT := (taylor2 (F1f t) (F1_cd ht0) _ (F1_hd ht0)).comp_tendsto hx
    refine (hT.neg_left.congr' ?_ hg)
    filter_upwards [hev] with k hk
    simp only [Function.comp, Pi.neg_apply]
    rw [renyi_eq_one hk.1 ht0 hk.2 ht1, F1_zero ht0]
    unfold Ap
    rw [if_pos rfl]
    ring
  · have hT := (taylor2 (fun x => Real.log (Gf p t x)) (logG_cd ht0 p) _ (logG_hd ht0 p)).comp_tendsto hx
    refine ((hT.const_mul_left (1 / (1 - p))).congr' ?_ hg)
    filter_upwards [hev] with k hk
    simp only [Function.comp]
    rw [renyi_eq hk.1 ht0 hk.2 p hp1 ht1, Gf_zero ht0, Real.log_one]
    unfold Ap
    rw [if_neg hp1]
    have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
    have hp1' : (p - 1) ≠ 0 := sub_ne_zero.mpr hp1
    have hk2 : ((k : ℝ) ^ 2) ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      positivity
    field_simp
    ring

end CIV2

namespace CIV2B

variable {k : ℕ}

lemma maxEnt_sq (hk : 1 ≤ k) :
    SuperaddPerm.maxEnt (Fin k) * SuperaddPerm.maxEnt (Fin k) = SuperaddPerm.maxEnt (Fin k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  ext a b
  simp only [Matrix.mul_apply, SuperaddPerm.maxEnt, Fintype.card_fin]
  by_cases ha : a.1 = a.2
  · by_cases hb : b.1 = b.2
    · simp only [ha, hb, true_and, and_true]
      have : ∀ c : Fin k × Fin k, (if c.1 = c.2 then (k : ℂ)⁻¹ else 0) *
          (if c.1 = c.2 then (k : ℂ)⁻¹ else 0) = if c.1 = c.2 then (k : ℂ)⁻¹ * (k : ℂ)⁻¹ else 0 := by
        intro c; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun c _ => this c), Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · simp [ha, hb]
  · simp [ha]

lemma trace_maxEnt (hk : 1 ≤ k) : (SuperaddPerm.maxEnt (Fin k)).trace = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [Matrix.trace, Matrix.diag, SuperaddPerm.maxEnt, Fintype.card_fin, and_self]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `(Z − α)(Z − β) = 0`. -/
lemma Z_minpoly (hk : 1 ≤ k) (t : ℝ) :
    (Zkt k t - ((alphaB k t : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *
      (Zkt k t - ((betaB k t : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) = 0 := by
  have h1 : Zkt k t - ((alphaB k t : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) =
      ((rkt k t : ℝ) : ℂ) • (SuperaddPerm.maxEnt (Fin k) - 1) := by
    unfold Zkt alphaB betaB
    rw [smul_sub]
    push_cast
    rw [add_smul]
    abel
  have h2 : Zkt k t - ((betaB k t : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) =
      ((rkt k t : ℝ) : ℂ) • SuperaddPerm.maxEnt (Fin k) := by
    unfold Zkt betaB
    abel
  rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, maxEnt_sq hk, Matrix.one_mul,
    sub_self, smul_zero, smul_zero]

/-- An eigenvector for every root of the characteristic polynomial. -/
lemma exists_eigvec {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (l : ℂ)
    (hl : l ∈ N.charpoly.roots) : ∃ v : ι → ℂ, v ≠ 0 ∧ N *ᵥ v = l • v := by
  have hne : N.charpoly ≠ 0 := (Matrix.charpoly_monic N).ne_zero
  have hroot := (Polynomial.mem_roots hne).mp hl
  have hdet : (Matrix.scalar ι l - N).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply] at hv
  rw [← hv]
  funext i
  simp [Matrix.mulVec_diagonal]

lemma toLp_ne_zero {ι : Type} [Fintype ι] (v : ι → ℂ) (hv : v ≠ 0) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  intro h
  apply hv
  have := congrArg WithLp.ofLp h
  simpa using this

lemma eig_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (l : ℂ)
    (hl : l ∈ N.charpoly.roots) : ‖l‖ ≤ SuperaddPerm.opNorm N := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec N l hl
  have hV := toLp_ne_zero v hv0
  have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) N) (WithLp.toLp 2 v)‖ ≤
      SuperaddPerm.opNorm N * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [Matrix.toEuclideanCLM_toLp, hv, WithLp.toLp_smul, norm_smul] at h1
  have hVp : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV)
  exact le_of_mul_le_mul_right h1 hVp

lemma opNorm_sub_comm {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    SuperaddPerm.opNorm (A - B) = SuperaddPerm.opNorm (B - A) := by
  unfold SuperaddPerm.opNorm
  rw [← neg_sub, map_neg, norm_neg]

lemma opNorm_le_add {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    SuperaddPerm.opNorm A ≤ SuperaddPerm.opNorm B + SuperaddPerm.opNorm (A - B) := by
  unfold SuperaddPerm.opNorm
  have : Matrix.toEuclideanCLM (𝕜 := ℂ) A =
      Matrix.toEuclideanCLM (𝕜 := ℂ) B + Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B) := by
    rw [← map_add]; congr 1; abel
  rw [this]
  exact norm_add_le _ _

/-- Eigenvalue localization near the two eigenvalues of `Z_{k,t}`. -/
lemma root_bound (hk : 1 ≤ k) (t : ℝ) (N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) (l : ℂ)
    (hl : l ∈ N.charpoly.roots) :
    ‖l - ((alphaB k t : ℝ) : ℂ)‖ * ‖l - ((betaB k t : ℝ) : ℂ)‖ ≤
      (‖l - ((betaB k t : ℝ) : ℂ)‖ +
        SuperaddPerm.opNorm (Zkt k t - ((alphaB k t : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ))) *
        SuperaddPerm.opNorm (N - Zkt k t) := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec N l hl
  set a : ℂ := ((alphaB k t : ℝ) : ℂ)
  set b : ℂ := ((betaB k t : ℝ) : ℂ)
  set Z := Zkt k t
  set e := (Z - N) *ᵥ v with he
  have hZv : Z *ᵥ v = l • v + e := by
    rw [he, Matrix.sub_mulVec, hv]; abel
  have hb : (Z - b • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ v = (l - b) • v + e := by
    rw [Matrix.sub_mulVec, hZv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]; abel
  have ha : (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ v = (l - a) • v + e := by
    rw [Matrix.sub_mulVec, hZv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]; abel
  have h0 : (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ
      ((Z - b • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, Z_minpoly hk t, Matrix.zero_mulVec]
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_smul, ha, smul_add, smul_smul] at h0
  have key : ((l - b) * (l - a)) • v =
      -((l - b) • e + (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ e) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h0
  have hk2 := congrArg (WithLp.toLp 2) key
  rw [WithLp.toLp_smul, WithLp.toLp_neg, WithLp.toLp_add, WithLp.toLp_smul] at hk2
  have hn := congrArg norm hk2
  rw [norm_smul, norm_neg] at hn
  set V : EuclideanSpace ℂ (Fin k × Fin k) := WithLp.toLp 2 v
  set E : EuclideanSpace ℂ (Fin k × Fin k) := WithLp.toLp 2 e
  have hE : ‖E‖ ≤ SuperaddPerm.opNorm (N - Z) * ‖V‖ := by
    have : E = Matrix.toEuclideanCLM (𝕜 := ℂ) (Z - N) V := by
      rw [Matrix.toEuclideanCLM_toLp]
    rw [this, opNorm_sub_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  have hT : ‖(WithLp.toLp 2 ((Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ e) :
      EuclideanSpace ℂ (Fin k × Fin k))‖ ≤
      SuperaddPerm.opNorm (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) * ‖E‖ := by
    rw [← Matrix.toEuclideanCLM_toLp]
    exact ContinuousLinearMap.le_opNorm _ _
  have hV := toLp_ne_zero v hv0
  have hVp : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV)
  have htri := norm_add_le ((l - b) • E)
    (WithLp.toLp 2 ((Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) *ᵥ e) :
      EuclideanSpace ℂ (Fin k × Fin k))
  rw [norm_smul] at htri
  have hmain : ‖(l - b) * (l - a)‖ * ‖V‖ ≤
      (‖l - b‖ + SuperaddPerm.opNorm (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ))) *
        (SuperaddPerm.opNorm (N - Z) * ‖V‖) := by
    rw [hn]
    calc _ ≤ _ := htri
      _ ≤ ‖l - b‖ * ‖E‖ + SuperaddPerm.opNorm (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) * ‖E‖ :=
          add_le_add le_rfl hT
      _ = (‖l - b‖ + SuperaddPerm.opNorm (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ))) * ‖E‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE
          (add_nonneg (norm_nonneg _) (by unfold SuperaddPerm.opNorm; positivity))
  rw [norm_mul, mul_comm ‖l - b‖] at hmain
  have : ‖l - a‖ * ‖l - b‖ * ‖V‖ ≤
      ((‖l - b‖ + SuperaddPerm.opNorm (Z - a • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ))) *
        SuperaddPerm.opNorm (N - Z)) * ‖V‖ := by linarith
  exact le_of_mul_le_mul_right this hVp

lemma entry_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ SuperaddPerm.opNorm A := by
  have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
    (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  have h2 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j (1 : ℂ))) i
  have h3 : (Matrix.toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j (1 : ℂ))).ofLp i = A i j := by
    rw [show (EuclideanSpace.single j (1 : ℂ)) = WithLp.toLp 2 (Pi.single j 1) from rfl,
      Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
    rfl
  rw [h3] at h2
  exact h2.trans h

lemma trace_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.trace‖ ≤ (Fintype.card ι : ℝ) * SuperaddPerm.opNorm A := by
  unfold Matrix.trace
  calc ‖∑ i, A.diag i‖ ≤ ∑ i, ‖A.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, SuperaddPerm.opNorm A := Finset.sum_le_sum (fun i _ => entry_le A i i)
    _ = (Fintype.card ι : ℝ) * SuperaddPerm.opNorm A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma trace_Z (hk : 1 ≤ k) (t : ℝ) :
    (Zkt k t).trace = ((rkt k t + (k : ℝ) ^ 2 * betaB k t : ℝ) : ℂ) := by
  unfold Zkt
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_maxEnt hk, Matrix.trace_one]
  unfold betaB
  simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
  push_cast
  ring

lemma card_roots (N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) :
    N.charpoly.roots.card = k * k := by
  have hs := IsAlgClosed.splits N.charpoly
  rw [Polynomial.splits_iff_card_roots.mp hs, Matrix.charpoly_natDegree_eq_dim]
  simp

lemma sum_re_roots (N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) :
    (N.charpoly.roots.map Complex.re).sum = N.trace.re := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  exact (map_multiset_sum Complex.reAddGroupHom _).symm

lemma abs_re_sub_le (l : ℂ) (x : ℝ) : |l.re - x| ≤ ‖l - (x : ℂ)‖ := by
  have := Complex.abs_re_le_norm (l - (x : ℂ))
  simpa using this

lemma sum_close (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) (ht1 : t < 1)
    (N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) (f : ℝ → ℝ) (η ρ : ℝ)
    (hfa : ∀ y, |y - alphaB k t| ≤ ρ → |f y - f (alphaB k t)| ≤ η)
    (hfb : ∀ y, |y - betaB k t| ≤ ρ → |f y - f (betaB k t)| ≤ η)
    (hloc : ∀ l ∈ N.charpoly.roots,
      ‖l - ((alphaB k t : ℝ) : ℂ)‖ ≤ ρ ∨ ‖l - ((betaB k t : ℝ) : ℂ)‖ ≤ ρ)
    (hsmall : (k : ℝ) ^ 2 * (ρ + SuperaddPerm.opNorm (N - Zkt k t)) < rkt k t) :
    |((spec N).map f).sum - (f (alphaB k t) + ((k : ℝ) ^ 2 - 1) * f (betaB k t))| ≤
      (k : ℝ) ^ 2 * η := by
  classical
  have hk1 : 1 ≤ k := by omega
  set α := alphaB k t
  set β := betaB k t
  set r := rkt k t
  have hαβ : α - β = r := by simp only [α, β, alphaB]; ring
  have hr := CIV2.rkt_pos hk ht0 hkt ht1
  set R := N.charpoly.roots with hR
  set P : ℂ → Prop := fun l => ‖l - ((α : ℝ) : ℂ)‖ ≤ ρ
  set A := R.filter P
  set B := R.filter (fun l => ¬ P l)
  have hRAB : A + B = R := Multiset.filter_add_not P R
  have hcard : Multiset.card A + Multiset.card B = k * k := by
    rw [← Multiset.card_add, hRAB, hR, card_roots]
  have hAre : ∀ l ∈ A, |l.re - α| ≤ ρ := by
    intro l hl
    exact (abs_re_sub_le l α).trans (Multiset.mem_filter.mp hl).2
  have hBre : ∀ l ∈ B, |l.re - β| ≤ ρ := by
    intro l hl
    have h1 := (Multiset.mem_filter.mp hl).2
    have h2 := hloc l (Multiset.mem_filter.mp hl).1
    rcases h2 with h2 | h2
    · exact absurd h2 h1
    · exact (abs_re_sub_le l β).trans h2
  -- trace estimate
  set δ := SuperaddPerm.opNorm (N - Zkt k t)
  have htr : |N.trace.re - (r + (k : ℝ) ^ 2 * β)| ≤ (k : ℝ) ^ 2 * δ := by
    have h1 := trace_le (N - Zkt k t)
    rw [Matrix.trace_sub, trace_Z hk1] at h1
    have hc : (Fintype.card (Fin k × Fin k) : ℝ) = (k : ℝ) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
    rw [hc] at h1
    have h2 := Complex.abs_re_le_norm (N.trace - ((r + (k : ℝ) ^ 2 * β : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    exact h2.trans h1
  have hsumre : (A.map Complex.re).sum + (B.map Complex.re).sum = N.trace.re := by
    rw [← Multiset.sum_add, ← Multiset.map_add, hRAB, hR, sum_re_roots]
  -- bounds on the two parts
  have hA1 : (A.map Complex.re).sum ≤ (Multiset.card A : ℝ) * (α + ρ) := by
    have := Multiset.sum_le_card_nsmul (A.map Complex.re) (α + ρ) (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx
      have := hAre l hl
      rw [abs_le] at this; linarith)
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  have hA2 : (Multiset.card A : ℝ) * (α - ρ) ≤ (A.map Complex.re).sum := by
    have := Multiset.card_nsmul_le_sum (s := A.map Complex.re) (a := α - ρ) (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx
      have := hAre l hl
      rw [abs_le] at this; linarith)
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  have hB1 : (B.map Complex.re).sum ≤ (Multiset.card B : ℝ) * (β + ρ) := by
    have := Multiset.sum_le_card_nsmul (B.map Complex.re) (β + ρ) (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx
      have := hBre l hl
      rw [abs_le] at this; linarith)
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  have hB2 : (Multiset.card B : ℝ) * (β - ρ) ≤ (B.map Complex.re).sum := by
    have := Multiset.card_nsmul_le_sum (s := B.map Complex.re) (a := β - ρ) (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx
      have := hBre l hl
      rw [abs_le] at this; linarith)
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  have hcardR : (Multiset.card A : ℝ) + (Multiset.card B : ℝ) = (k : ℝ) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hcard
    simp only [Nat.cast_add, Nat.cast_mul] at this
    rw [this]; ring
  have hρ0 : 0 ≤ ρ ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hR0
      rcases hloc l hl with h | h
      · exact (norm_nonneg _).trans h
      · exact (norm_nonneg _).trans h
  -- the count of roots near α is one
  have hm : Multiset.card A = 1 := by
    have hδ0 : 0 ≤ δ := by simp only [δ]; unfold SuperaddPerm.opNorm; positivity
    rw [abs_le] at htr
    have hK : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have e1 : (Multiset.card A : ℝ) * r < 2 * r := by
      have : (Multiset.card A : ℝ) * (α - ρ) + (Multiset.card B : ℝ) * (β - ρ) ≤
          r + (k : ℝ) ^ 2 * β + (k : ℝ) ^ 2 * δ := by linarith
      have e : (Multiset.card A : ℝ) * (α - ρ) + (Multiset.card B : ℝ) * (β - ρ) =
          (Multiset.card A : ℝ) * (α - β) + ((Multiset.card A : ℝ) + (Multiset.card B : ℝ)) * β -
            ((Multiset.card A : ℝ) + (Multiset.card B : ℝ)) * ρ := by ring
      rw [e, hcardR, hαβ] at this
      nlinarith
    have e2 : 0 < (Multiset.card A : ℝ) * r := by
      have : r + (k : ℝ) ^ 2 * β - (k : ℝ) ^ 2 * δ ≤
          (Multiset.card A : ℝ) * (α + ρ) + (Multiset.card B : ℝ) * (β + ρ) := by linarith
      have e : (Multiset.card A : ℝ) * (α + ρ) + (Multiset.card B : ℝ) * (β + ρ) =
          (Multiset.card A : ℝ) * (α - β) + ((Multiset.card A : ℝ) + (Multiset.card B : ℝ)) * β +
            ((Multiset.card A : ℝ) + (Multiset.card B : ℝ)) * ρ := by ring
      rw [e, hcardR, hαβ] at this
      nlinarith
    have h1 : (Multiset.card A : ℝ) < 2 := by nlinarith
    have h2 : (0 : ℝ) < (Multiset.card A : ℝ) := by
      by_contra h
      push Not at h
      nlinarith
    have h1' : Multiset.card A < 2 := by exact_mod_cast h1
    have h2' : 0 < Multiset.card A := by exact_mod_cast h2
    omega
  obtain ⟨l0, hl0⟩ := Multiset.card_eq_one.mp hm
  have hl0A : l0 ∈ A := by rw [hl0]; exact Multiset.mem_singleton_self l0
  have hcardB : (Multiset.card B : ℝ) = (k : ℝ) ^ 2 - 1 := by
    rw [hm] at hcardR; push_cast at hcardR; linarith
  -- the sum
  have hspec : ((spec N).map f).sum = f l0.re + (B.map (fun l => f l.re)).sum := by
    unfold spec
    rw [Multiset.map_map, ← hR, ← hRAB, Multiset.map_add, Multiset.sum_add, hl0]
    simp
  rw [hspec]
  have hB : |(B.map (fun l => f l.re)).sum - ((k : ℝ) ^ 2 - 1) * f β| ≤ ((k : ℝ) ^ 2 - 1) * η := by
    have e : (B.map (fun l => f l.re)).sum - ((k : ℝ) ^ 2 - 1) * f β =
        (B.map (fun l => f l.re - f β)).sum := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcardB]
    rw [e]
    calc |(B.map (fun l => f l.re - f β)).sum| ≤ ((B.map (fun l => f l.re - f β)).map abs).sum :=
          Multiset.abs_sum_le_sum_abs
      _ ≤ (Multiset.card B : ℝ) * η := by
          have := Multiset.sum_le_card_nsmul ((B.map (fun l => f l.re - f β)).map abs) η (by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
            obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hy
            exact hfb l.re (hBre l hl))
          rwa [Multiset.card_map, Multiset.card_map, nsmul_eq_mul] at this
      _ = ((k : ℝ) ^ 2 - 1) * η := by rw [hcardB]
  have hA : |f l0.re - f α| ≤ η := hfa l0.re (hAre l0 hl0A)
  calc |f l0.re + (B.map (fun l => f l.re)).sum - (f α + ((k : ℝ) ^ 2 - 1) * f β)|
      = |(f l0.re - f α) + ((B.map (fun l => f l.re)).sum - ((k : ℝ) ^ 2 - 1) * f β)| := by
        congr 1; ring
    _ ≤ |f l0.re - f α| + |(B.map (fun l => f l.re)).sum - ((k : ℝ) ^ 2 - 1) * f β| := abs_add_le _ _
    _ ≤ η + ((k : ℝ) ^ 2 - 1) * η := add_le_add hA hB
    _ = (k : ℝ) ^ 2 * η := by ring

lemma opNorm_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ SuperaddPerm.opNorm A := by
  unfold SuperaddPerm.opNorm; positivity

lemma betaB_pos (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) :
    0 < betaB k t := by
  have h := CIV2.rkt_lt_one hk ht0 hkt
  unfold betaB
  have : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  apply div_pos _ this
  linarith

lemma alphaB_pos (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) (ht1 : t < 1) :
    0 < alphaB k t := by
  have h1 := betaB_pos hk t ht0 hkt
  have h2 := CIV2.rkt_pos hk ht0 hkt ht1
  unfold alphaB
  linarith

lemma sum_cont (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) (ht1 : t < 1)
    (f : ℝ → ℝ) (hfa : ContinuousAt f (alphaB k t)) (hfb : ContinuousAt f (betaB k t))
    (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ,
      SuperaddPerm.opNorm (N - Zkt k t) < δ →
      |((spec N).map f).sum - (f (alphaB k t) + ((k : ℝ) ^ 2 - 1) * f (betaB k t))| ≤
        (k : ℝ) ^ 2 * η := by
  have hk1 : 1 ≤ k := by omega
  set α := alphaB k t
  set β := betaB k t
  set r := rkt k t
  have hr := CIV2.rkt_pos hk ht0 hkt ht1
  have hβ := betaB_pos hk t ht0 hkt
  have hK2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.continuousAt_iff.mp hfa η hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.continuousAt_iff.mp hfb η hη
  set ρ := min (min ρ₁ ρ₂ / 2) (r / (2 * (k : ℝ) ^ 2)) with hρdef
  have hρ0 : 0 < ρ := by
    rw [hρdef]; apply lt_min; · positivity
    · positivity
  have hρ1 : ρ < ρ₁ := by
    have : ρ ≤ min ρ₁ ρ₂ / 2 := min_le_left _ _
    have : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left _ _
    linarith
  have hρ2 : ρ < ρ₂ := by
    have : ρ ≤ min ρ₁ ρ₂ / 2 := min_le_left _ _
    have : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right _ _
    linarith
  have hρr : ρ ≤ r / (2 * (k : ℝ) ^ 2) := min_le_right _ _
  set C := SuperaddPerm.opNorm (Zkt k t - ((α : ℝ) : ℂ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ))
  set K := SuperaddPerm.opNorm (Zkt k t) + 1 + β + C with hKdef
  have hC0 : 0 ≤ C := opNorm_nonneg' _
  have hZ0 : 0 ≤ SuperaddPerm.opNorm (Zkt k t) := opNorm_nonneg' _
  have hK0 : 0 < K := by rw [hKdef]; linarith
  set δ := min (min 1 (ρ ^ 2 / K)) (r / (4 * (k : ℝ) ^ 2)) with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]; apply lt_min; apply lt_min; · norm_num
    · positivity
    · positivity
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ ρ ^ 2 / K := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ r / (4 * (k : ℝ) ^ 2) := min_le_right _ _
  refine ⟨δ, hδ0, fun N hN => ?_⟩
  set d := SuperaddPerm.opNorm (N - Zkt k t)
  have hd0 : 0 ≤ d := opNorm_nonneg' _
  apply sum_close hk t ht0 hkt ht1 N f η ρ
  · intro y hy
    have := h₁ (show dist y α < ρ₁ by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  · intro y hy
    have := h₂ (show dist y β < ρ₂ by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  · intro l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hrb := root_bound hk1 t N l hl
    have hl1 : ‖l‖ ≤ SuperaddPerm.opNorm (Zkt k t) + d := by
      have := eig_norm_le N l hl
      have h2 := opNorm_le_add N (Zkt k t)
      linarith
    have hlb : ‖l - ((β : ℝ) : ℂ)‖ ≤ SuperaddPerm.opNorm (Zkt k t) + 1 + β := by
      have := norm_sub_le l ((β : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ] at this
      linarith
    have hprod : ρ * ρ < ‖l - ((α : ℝ) : ℂ)‖ * ‖l - ((β : ℝ) : ℂ)‖ :=
      mul_lt_mul'' ha hb hρ0.le hρ0.le
    have h3 : (‖l - ((β : ℝ) : ℂ)‖ + C) * d ≤ K * d :=
      mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith) hd0
    have h4 : K * d < ρ ^ 2 := by
      have : d < ρ ^ 2 / K := lt_of_lt_of_le hN hδ2
      rw [lt_div_iff₀ hK0] at this
      linarith
    nlinarith
  · have : (k : ℝ) ^ 2 * (ρ + d) < r := by
      have h1 : (k : ℝ) ^ 2 * ρ ≤ r / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_left hρr hK2.le
        rw [show (k : ℝ) ^ 2 * (r / (2 * (k : ℝ) ^ 2)) = r / 2 by field_simp] at this
        linarith
      have h2 : (k : ℝ) ^ 2 * d < r / 2 := by
        have : d < r / (4 * (k : ℝ) ^ 2) := lt_of_lt_of_le hN hδ3
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith
      linarith
    exact this

lemma renyi_cont (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) (ht1 : t < 1)
    (p : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ N : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ,
      SuperaddPerm.opNorm (N - Zkt k t) < δ → renyi p N < renyiM p (lamBell k t) + ε := by
  have hα := alphaB_pos hk t ht0 hkt ht1
  have hβ := betaB_pos hk t ht0 hkt
  have hK2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  unfold renyi
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨δ, hδ, hN⟩ := sum_cont hk t ht0 hkt ht1 Real.negMulLog
      Real.continuous_negMulLog.continuousAt Real.continuous_negMulLog.continuousAt
      (ε / (2 * (k : ℝ) ^ 2)) (by positivity)
    refine ⟨δ, hδ, fun N hNd => ?_⟩
    have h := hN N hNd
    rw [show (k : ℝ) ^ 2 * (ε / (2 * (k : ℝ) ^ 2)) = ε / 2 by field_simp] at h
    unfold renyiM
    rw [if_pos rfl, if_pos rfl, CIV2.sum_lamBell hk ht0 hkt]
    rw [abs_le] at h
    linarith
  · set f : ℝ → ℝ := fun x => x ^ p
    have hfa : ContinuousAt f (alphaB k t) := Real.continuousAt_rpow_const _ _ (Or.inl hα.ne')
    have hfb : ContinuousAt f (betaB k t) := Real.continuousAt_rpow_const _ _ (Or.inl hβ.ne')
    set SZ := f (alphaB k t) + ((k : ℝ) ^ 2 - 1) * f (betaB k t) with hSZ
    have hSZ0 : 0 < SZ := by
      have h1 : 0 < f (alphaB k t) := Real.rpow_pos_of_pos hα p
      have h2 : 0 ≤ ((k : ℝ) ^ 2 - 1) * f (betaB k t) := by
        apply mul_nonneg
        · have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        · exact (Real.rpow_pos_of_pos hβ p).le
      linarith
    have hg : ContinuousAt (fun s => Real.log s / (1 - p)) SZ :=
      (Real.continuousAt_log hSZ0.ne').div_const _
    obtain ⟨η₀, hη₀, hg'⟩ := Metric.continuousAt_iff.mp hg ε hε
    obtain ⟨δ, hδ, hN⟩ := sum_cont hk t ht0 hkt ht1 f hfa hfb (η₀ / (2 * (k : ℝ) ^ 2)) (by positivity)
    refine ⟨δ, hδ, fun N hNd => ?_⟩
    have h := hN N hNd
    rw [show (k : ℝ) ^ 2 * (η₀ / (2 * (k : ℝ) ^ 2)) = η₀ / 2 by field_simp] at h
    have h2 := hg' (show dist ((spec N).map f).sum SZ < η₀ by
      rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h2
    unfold renyiM
    rw [if_neg hp1, if_neg hp1, CIV2.sum_lamBell hk ht0 hkt]
    rw [abs_lt] at h2
    have : Real.log ((spec N).map f).sum / (1 - p) < Real.log SZ / (1 - p) + ε := by linarith
    exact this

lemma L_nonneg (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : 1 < (k : ℝ) ^ 2 * t) (ht1 : t < 1)
    (p : ℝ) (hp : 0 < p) : 0 ≤ renyiM p (lamBell k t) := by
  have hα := alphaB_pos hk t ht0 hkt ht1
  have hβ := betaB_pos hk t ht0 hkt
  have hK : (3 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hsum1 : alphaB k t + ((k : ℝ) ^ 2 - 1) * betaB k t = 1 := by
    have hk2 : (k : ℝ) ^ 2 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    unfold alphaB betaB
    field_simp
    ring
  have hα1 : alphaB k t ≤ 1 := by nlinarith
  have hβ1 : betaB k t ≤ 1 := by nlinarith
  unfold renyiM
  rw [CIV2.sum_lamBell hk ht0 hkt, CIV2.sum_lamBell hk ht0 hkt]
  by_cases hp1 : p = 1
  · rw [if_pos hp1]
    have h1 := Real.negMulLog_nonneg hα.le hα1
    have h2 := Real.negMulLog_nonneg hβ.le hβ1
    nlinarith
  · rw [if_neg hp1]
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have h1 := Real.self_le_rpow_of_le_one hα.le hα1 hlt.le
      have h2 := Real.self_le_rpow_of_le_one hβ.le hβ1 hlt.le
      have hS : 1 ≤ alphaB k t ^ p + ((k : ℝ) ^ 2 - 1) * betaB k t ^ p := by nlinarith
      apply div_nonneg (Real.log_nonneg hS) (by linarith)
    · have h1 := Real.rpow_le_self_of_le_one hα.le hα1 hgt.le
      have h2 := Real.rpow_le_self_of_le_one hβ.le hβ1 hgt.le
      have hS : alphaB k t ^ p + ((k : ℝ) ^ 2 - 1) * betaB k t ^ p ≤ 1 := by nlinarith
      have hS0 : 0 < alphaB k t ^ p + ((k : ℝ) ^ 2 - 1) * betaB k t ^ p := by
        have := Real.rpow_pos_of_pos hα p
        have := Real.rpow_pos_of_pos hβ p
        nlinarith
      apply div_nonneg_of_nonpos (Real.log_nonpos hS0.le hS) (by linarith)

lemma maxEnt_density (n : ℕ) (hn : 1 ≤ n) : SuperaddPerm.IsDensity (SuperaddPerm.maxEnt (Fin n)) := by
  refine ⟨?_, trace_maxEnt hn⟩
  set w : Fin n × Fin n → ℂ := fun a => if a.1 = a.2 then 1 else 0
  have h : SuperaddPerm.maxEnt (Fin n) = ((n : ℂ))⁻¹ • Matrix.vecMulVec w (star w) := by
    ext a b
    simp only [SuperaddPerm.maxEnt, Fintype.card_fin, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, w, smul_eq_mul]
    split_ifs <;> simp_all
  rw [h]
  apply (Matrix.posSemidef_vecMulVec_self_star w).smul
  have : ((n : ℂ))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.zero_le_real]
  positivity

lemma Smin_lt {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (p : ℝ)
    (Φ : Matrix A A ℂ → Matrix B B ℂ) (ρ : Matrix A A ℂ) (hρ : SuperaddPerm.IsDensity ρ)
    (c : ℝ) (hc : 0 < c) (h : renyi p (Φ ρ) < c) : Smin p Φ < c := by
  unfold Smin
  by_cases hb : BddBelow ((fun ρ => renyi p (Φ ρ)) '' {ρ | SuperaddPerm.IsDensity ρ})
  · exact lt_of_le_of_lt (csInf_le hb ⟨ρ, hρ, rfl⟩) h
  · rw [Real.sInf_of_not_bddBelow hb]; exact hc

end CIV2B

open CIV2B in
lemma part43_aux (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hM : M.Indep) (p : ℝ) (hp : 0 < p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Smin p (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))) <
        renyiM p (lamBell k t) + ε := by
  have hIV := RenyiNonaddAllP.theorem_IV_1 μ k hk t ht1 ht2 M hM
  have hK2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have hkt : 1 < (k : ℝ) ^ 2 * t := by
    rw [div_lt_iff₀ hK2] at ht1; linarith
  filter_upwards [hIV] with ω hω
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := renyi_cont hk t ht0 hkt ht2 p ε hε
  have hev := hω.eventually (eventually_lt_nhds hδ)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hL := L_nonneg hk t ht0 hkt ht2 p hp
  exact Smin_lt p _ (SuperaddPerm.maxEnt (Fin n)) (maxEnt_density n hn1) _ (by linarith)
    (hcont _ hn)

/-- **Corollary IV.2** (arXiv:2607.15210v2, p. 9). (43): for fixed `k ≥ 2`, `t ∈ (k⁻², 1)`, `p > 0`,
in the Section-III model, almost surely `limsup_n S^min_p(Φ_n ⊗ Φ̄_n) ≤ S_p(λ^Bell_{k,t})`
(stated as: for every `ε > 0`, eventually `S^min_p(Φ_n ⊗ Φ̄_n) < S_p(λ^Bell_{k,t}) + ε`).
(44): for fixed `t ∈ (0,1)`, `p > 0`, `S_p(λ^Bell_{k,t}) = 2 log k − A_p(t)/k² + O(k⁻⁴)`. -/
theorem solution :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (k : ℕ) (_ : 2 ≤ k) (t : ℝ) (_ : 1 / (k : ℝ) ^ 2 < t) (_ : t < 1)
        (M : HaarProjSeq Ω μ k t), M.Indep → ∀ p : ℝ, 0 < p →
        ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          Smin p (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))) <
            renyiM p (lamBell k t) + ε) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ∀ p : ℝ, 0 < p →
      (fun k : ℕ => renyiM p (lamBell k t) - (2 * Real.log (k : ℝ) - Ap p t / (k : ℝ) ^ 2))
        =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-4 : ℝ))) := by
  refine ⟨fun Ω _ μ _ k hk t ht1 ht2 M hM p hp => part43_aux Ω μ k hk t ht1 ht2 M hM p hp, ?_⟩
  intro t ht0 ht1 p hp
  exact CIV2.part44 t ht0 ht1 p hp
