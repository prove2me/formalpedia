-- Prove2me | solution 1 for FiniteEnergyPlane.omega0_ds_dt_eq_ds_sub_dt_liouville
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:28:50.315461+00:00
-- url     : https://prove2.me/submissions/4d372d57-0b28-4638-be1d-ad0cff8d78b2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

open FiniteEnergyPlane

/-! Basic identities for `j0`, `dot`, `ω₀` (copied, renamed, from the `ka_*` helpers). -/

set_option linter.unusedSimpArgs false

def lrp_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def lrp_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem lrp_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((lrp_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold lrp_sig; split_ifs <;> rfl

theorem lrp_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sig (lrp_sig k) = k := by
  ext
  rw [lrp_sig_val, lrp_sig_val]
  split_ifs <;> omega

theorem lrp_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sgn (lrp_sig k) = - lrp_sgn k := by
  unfold lrp_sgn
  rw [lrp_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem lrp_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sgn k * lrp_sgn k = 1 := by
  unfold lrp_sgn; split_ifs <;> norm_num

def lrp_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm lrp_sig lrp_sig_sig

theorem lrp_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sigE n k = lrp_sig k := rfl

theorem lrp_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = lrp_sgn k * v (lrp_sig k) := by
  unfold j0 lrp_sgn lrp_sig
  split_ifs <;> simp

theorem lrp_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [lrp_j0_apply, lrp_j0_apply, lrp_sig_sig, lrp_sgn_sig]
  simp only [Pi.neg_apply]
  have := lrp_sgn_sq k
  linear_combination (-(v k)) * this

theorem lrp_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem lrp_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.add_apply]; ring

theorem lrp_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.sub_apply]; ring

theorem lrp_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrp_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [lrp_dot_comm, lrp_dot_smul_right, lrp_dot_comm]

theorem lrp_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [lrp_dot_comm, lrp_dot_add_right, lrp_dot_comm, lrp_dot_comm u]

theorem lrp_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [lrp_dot_comm, lrp_dot_sub_right, lrp_dot_comm, lrp_dot_comm u]

theorem lrp_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem lrp_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [lrp_dot_comm, lrp_dot_neg_right, lrp_dot_comm]

theorem lrp_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (lrp_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [lrp_sigE_apply, lrp_j0_apply, lrp_sig_sig, lrp_sgn_sig]
  ring

theorem lrp_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [lrp_dot_j0_left, lrp_j0_j0, lrp_dot_neg_right, neg_neg]

theorem lrp_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := lrp_dot_j0_left u u
  rw [lrp_dot_comm] at this
  linarith

theorem lrp_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem lrp_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [lrp_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrp_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [lrp_dot_j0_j0, lrp_fderiv_eq_dot, lrp_dot_comm]

theorem lrp_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [lrp_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [lrp_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, lrp_fderiv_eq_dot, lrp_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [lrp_j0_smul, lrp_j0_j0, lrp_dot_smul_left, lrp_dot_neg_left,
      ← lrp_fderiv_eq_dot, hw]; ring

theorem lrp_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [lrp_j0_add, lrp_dot_add_left]
theorem lrp_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [lrp_dot_add_right]
theorem lrp_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [lrp_j0_sub, lrp_dot_sub_left]
theorem lrp_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [lrp_dot_sub_right]
theorem lrp_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [lrp_j0_smul, lrp_dot_smul_left]
theorem lrp_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [lrp_dot_smul_right]
theorem lrp_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [lrp_dot_j0_left, lrp_dot_comm]
theorem lrp_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := lrp_om_anti u u; linarith

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

noncomputable section

/-- `ω₀` on `V n` as a continuous bilinear map. -/
def lrpOm (n : ℕ) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V n →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ omega0 lrp_om_add_left lrp_om_smul_left
        (fun m n₁ n₂ => lrp_om_add_right n₁ n₂ m) (fun c m n => lrp_om_smul_right c n m))

theorem lrpOm_apply {n : ℕ} (x v : V n) : lrpOm n x v = omega0 x v := by
  simp [lrpOm]

theorem lrp_two_le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The directional derivative field `y ↦ Df(y) v` of a `C²` map and its derivative. -/
theorem lrp_hasFDerivAt_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (hf : ContDiff ℝ 2 f) (v z : ℂ) :
    ∃ L : ℂ →L[ℝ] F, HasFDerivAt (fun y => fderiv ℝ f y v) L z ∧
      ∀ w, L w = fderiv ℝ (fderiv ℝ f) z w v := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (h1.differentiable (by norm_num)) z
  refine ⟨_, hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z), fun w => ?_⟩
  simp

theorem lrp_hasFDerivAt_liouville {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f) (v z : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun y => liouville (f y) (fderiv ℝ f y v)) L z ∧
      ∀ w, L w = (omega0 (f z) (fderiv ℝ (fderiv ℝ f) z w v) +
        omega0 (fderiv ℝ f z w) (fderiv ℝ f z v)) / 2 := by
  obtain ⟨L, hL, hLw⟩ := lrp_hasFDerivAt_dir f hf v z
  have hfd : DifferentiableAt ℝ f z := (hf.differentiable (by norm_num)) z
  have hB := (lrpOm n).hasFDerivAt_of_bilinear hfd.hasFDerivAt hL
  have hB2 := hB.const_mul (1 / 2 : ℝ)
  have heq : (fun y => liouville (f y) (fderiv ℝ f y v)) =
      fun y => (1 / 2 : ℝ) * lrpOm n (f y) (fderiv ℝ f y v) := by
    funext y; rw [lrpOm_apply]; unfold liouville; ring
  rw [heq]
  refine ⟨_, hB2, fun w => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, smul_eq_mul,
    ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, lrpOm_apply, hLw]
  ring

/-- `d(f*λ₀) = f*ω₀` in coordinates. -/
theorem lrp_curl {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    fderiv ℝ (fun y => liouville (f y) (fderiv ℝ f y Complex.I)) z 1 -
      fderiv ℝ (fun y => liouville (f y) (fderiv ℝ f y 1)) z Complex.I =
      omega0 (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I) := by
  obtain ⟨L1, hL1, hL1w⟩ := lrp_hasFDerivAt_liouville f hf Complex.I z
  obtain ⟨L2, hL2, hL2w⟩ := lrp_hasFDerivAt_liouville f hf 1 z
  rw [hL1.fderiv, hL2.fderiv, hL1w, hL2w]
  have hsymm := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField])
  rw [hsymm Complex.I 1, lrp_om_anti (fderiv ℝ f z Complex.I) (fderiv ℝ f z 1)]
  ring

theorem omega0_ds_dt_eq_ds_sub_dt_liouville_aux {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f)
    (z : ℂ) :
    omega0 (ds f z) (dt f z) =
      ds (fun y => liouville (f y) (dt f y)) z - dt (fun y => liouville (f y) (ds f y)) z := by
  unfold ds dt
  exact (lrp_curl f hf z).symm

end

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f)
    (z : ℂ) :
    omega0 (ds f z) (dt f z) =
      ds (fun y => liouville (f y) (dt f y)) z - dt (fun y => liouville (f y) (ds f y)) z :=
  omega0_ds_dt_eq_ds_sub_dt_liouville_aux f hf z
