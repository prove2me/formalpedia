-- Prove2me | solution 1 for FiniteEnergyPlane.exists_ball_piDs_eq_zero_or_isolated
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-03T08:54:58.667866+00:00
-- url     : https://prove2.me/submissions/83a295df-b1a1-451d-9770-a82150aba3a8

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_35.hex_25.Thm_FiniteEnergyPlane_continuousAt_xiCoordC
import Theorems.hex_25.hex_83.Thm_FiniteEnergyPlane_im_conj_xiCoordC_mul
import Theorems.hex_a6.hex_5a.Thm_FiniteEnergyPlane_exists_ball_hasLoopWind_re_mul_add_im_mul
import Theorems.hex_d7.hex_91.Thm_JHolomorphic_exists_factorization_of_norm_dbar_le
import Theorems.hex_12.hex_fe.Thm_FiniteEnergyPlane_norm_dbar_xiPart_le_on

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane
open scoped ContDiff Topology in
open scoped ContDiff Topology

/-! Basic identities for the symplectization of a star-shaped level (copied, renamed, from the
`ka_*` helpers of accepted solution a386257a). -/


set_option linter.unusedSimpArgs false

def ka_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def ka_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem ka_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((ka_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold ka_sig; split_ifs <;> rfl

theorem ka_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sig (ka_sig k) = k := by
  ext
  rw [ka_sig_val, ka_sig_val]
  split_ifs <;> omega

theorem ka_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn (ka_sig k) = - ka_sgn k := by
  unfold ka_sgn
  rw [ka_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem ka_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn k * ka_sgn k = 1 := by
  unfold ka_sgn; split_ifs <;> norm_num

def ka_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm ka_sig ka_sig_sig

theorem ka_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sigE n k = ka_sig k := rfl

theorem ka_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = ka_sgn k * v (ka_sig k) := by
  unfold j0 ka_sgn ka_sig
  split_ifs <;> simp

theorem ka_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [ka_j0_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  simp only [Pi.neg_apply]
  have := ka_sgn_sq k
  linear_combination (-(v k)) * this

theorem ka_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [ka_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem ka_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [ka_j0_apply, Pi.add_apply]; ring

theorem ka_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [ka_j0_apply, Pi.sub_apply]; ring

theorem ka_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem ka_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [ka_dot_comm, ka_dot_smul_right, ka_dot_comm]

theorem ka_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [ka_dot_comm, ka_dot_add_right, ka_dot_comm, ka_dot_comm u]

theorem ka_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [ka_dot_comm, ka_dot_sub_right, ka_dot_comm, ka_dot_comm u]

theorem ka_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem ka_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [ka_dot_comm, ka_dot_neg_right, ka_dot_comm]

theorem ka_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (ka_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [ka_sigE_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  ring

theorem ka_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [ka_dot_j0_left, ka_j0_j0, ka_dot_neg_right, neg_neg]

theorem ka_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := ka_dot_j0_left u u
  rw [ka_dot_comm] at this
  linarith

theorem ka_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem ka_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [ka_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem ka_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [ka_dot_j0_j0, ka_fderiv_eq_dot, ka_dot_comm]

theorem ka_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [ka_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [ka_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, ka_fderiv_eq_dot, ka_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [ka_j0_smul, ka_j0_j0, ka_dot_smul_left, ka_dot_neg_left,
      ← ka_fderiv_eq_dot, hw]; ring

theorem ka_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [ka_j0_add, ka_dot_add_left]
theorem ka_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [ka_dot_add_right]
theorem ka_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [ka_j0_sub, ka_dot_sub_left]
theorem ka_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [ka_dot_sub_right]
theorem ka_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [ka_j0_smul, ka_dot_smul_left]
theorem ka_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [ka_dot_smul_right]
theorem ka_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [ka_dot_j0_left, ka_dot_comm]
theorem ka_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := ka_om_anti u u; linarith

theorem ka_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem ka_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem ka_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (ka_scale_spec H hH y hy)
  rw [h1, h2]

theorem ka_scale_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y₀ : V n)
    (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y₀ := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y₀ hy₀
  set r := scaleToS H y₀
  set f : V n × ℝ → ℝ := fun p => H (p.2 • p.1) with hf
  have hfc : ContDiff ℝ ∞ f := hH.1.comp (ContDiff.smul contDiff_snd contDiff_fst)
  set u : V n × ℝ := (y₀, r)
  have cdf : ContDiffAt ℝ ∞ f u := hfc.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- derivative
  have hg : HasFDerivAt (fun p : V n × ℝ => p.2 • p.1)
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀) u := by
    have h1 : HasFDerivAt (fun p : V n × ℝ => p.2) (ContinuousLinearMap.snd ℝ (V n) ℝ) u :=
      hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : V n × ℝ => p.1) (ContinuousLinearMap.fst ℝ (V n) ℝ) u :=
      hasFDerivAt_fst
    exact h1.smul h2
  have hHd : HasFDerivAt H (fderiv ℝ H (r • y₀)) (r • y₀) :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hfd : HasFDerivAt f ((fderiv ℝ H (r • y₀)).comp
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀)) u :=
    hHd.comp u hg
  have hpos : 0 < fderiv ℝ H (r • y₀) y₀ := by
    have := hH.2.2 (r • y₀) hHx
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hr.le
  set c := fderiv ℝ H (r • y₀) y₀
  have hL1 : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ) 1 = c := by
    rw [hfd.fderiv]; simp [c]
  have if₂ : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [show c⁻¹ = c⁻¹ • (1:ℝ) by simp, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply, hL1]
      simp [inv_mul_cancel₀ hpos.ne']
  set ψ := ContDiffAt.implicitFunction cdf pn if₂
  have hψc : ContDiffAt ℝ ∞ ψ y₀ := ContDiffAt.contDiffAt_implicitFunction cdf pn if₂
  have hψ0 : ψ y₀ = r := ContDiffAt.implicitFunction_apply_self cdf pn if₂
  have hψeq := ContDiffAt.eventually_apply_implicitFunction cdf pn if₂
  have hψpos : ∀ᶠ y in 𝓝 y₀, 0 < ψ y := by
    have := hψc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < ψ y₀ by rw [hψ0]; exact hr))
    exact this
  have hne : ∀ᶠ y in 𝓝 y₀, y ≠ 0 := isOpen_ne.mem_nhds hy₀
  have hev : ψ =ᶠ[𝓝 y₀] scaleToS H := by
    filter_upwards [hψeq, hψpos, hne] with y h1 h2 h3
    have h1' : H (ψ y • y) = 1 := by
      have : f (y, ψ y) = f u := h1
      simp only [hf, u] at this
      rw [this, hHx]
    exact (ka_scale_unique H hH y h3 (ψ y) h2 h1').symm
  exact hψc.congr_of_eventuallyEq hev.symm


theorem ka_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => ka_sgn k * v (ka_sig k) := by
    funext v; exact ka_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (ka_sig k))

theorem ka_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

theorem ka_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (ka_dH_contDiff H hH).clm_apply contDiff_const

theorem ka_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := ka_j0_contDiff.comp (ka_grad_contDiff H hH)

theorem ka_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp ka_j0_contDiff).smul contDiff_const

theorem ka_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (ka_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [ka_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (ka_hamVF_contDiff H hH.1).contDiffAt

theorem ka_scale_hasFDerivAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) :
    HasFDerivAt (scaleToS H)
      ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)) y := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hy
  have hd : DifferentiableAt ℝ (scaleToS H) y :=
    (ka_scale_contDiffAt H hH y hy).differentiableAt (by simp)
  set r := scaleToS H y
  set x := proj H y
  have hxr : x = r • y := rfl
  set L := fderiv ℝ (scaleToS H) y
  have hm : HasFDerivAt (fun y' => scaleToS H y' • y') (r • ContinuousLinearMap.id ℝ (V n) +
      L.smulRight y) y := hd.hasFDerivAt.smul (hasFDerivAt_id y)
  have hHd : HasFDerivAt H (fderiv ℝ H x) x :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hg := hHd.comp y hm
  have hev : (H ∘ fun y' => scaleToS H y' • y') =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
    exact (ka_scale_spec H hH y' hy').2
  have h0 := hg.fderiv
  rw [hev.fderiv_eq, fderiv_fun_const] at h0
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hHx
  have hL : ∀ v, L v = -(r ^ 2 / fderiv ℝ H x x) * fderiv ℝ H x v := by
    intro v
    have := congrArg (fun T => T v) h0
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul] at this
    have hxy : fderiv ℝ H x y = fderiv ℝ H x x / r := by
      rw [hxr, map_smul, smul_eq_mul]; field_simp
    rw [hxy] at this
    field_simp
    field_simp at this
    linarith
  have : L = (-(r ^ 2 / fderiv ℝ H x x)) • fderiv ℝ H x := by
    ext1 v; rw [hL v]; rfl
  rw [← this]; exact hd.hasFDerivAt

theorem ka_hol_abstract {n : ℕ} (A B : V n) (P : V n → Prop) (J' : V n →L[ℝ] V n)
    (α β : V n →L[ℝ] ℝ)
    (hW : ∀ v, P (v - α v • A - β v • B)) (hJP : ∀ w, P w → P (J' w))
    (hαA : α A = 1) (hαB : α B = 0) (hβA : β A = 0) (hβB : β B = 1)
    (hαP : ∀ w, P w → α w = 0) (hβP : ∀ w, P w → β w = 0)
    (hB : ∀ w, P w → omega0 B w = 0) (us ut : V n)
    (hhol : us + (α ut • B - β ut • A + J' (ut - α ut • A - β ut • B)) = 0) :
    α us = β ut ∧ α ut = - β us ∧
      omega0 (us - α us • A) (ut - α ut • A) =
        omega0 (ut - α ut • A - β ut • B) (J' (ut - α ut • A - β ut • B)) ∧
      (β us = 0 → β ut = 0 → ut - α ut • A - β ut • B = 0 → us = 0 ∧ ut = 0) := by
  set w := ut - α ut • A - β ut • B with hwdef
  have hPw : P w := hW ut
  have hPJw := hJP _ hPw
  have hs : us = -(α ut • B - β ut • A + J' w) := eq_neg_of_add_eq_zero_left hhol
  have e1 : α us = β ut := by
    rw [hs, map_neg, map_add, hαP _ hPJw]
    simp only [map_sub, map_smul, hαA, hαB, smul_eq_mul]; ring
  have e2 : β us = - α ut := by
    rw [hs, map_neg, map_add, hβP _ hPJw]
    simp only [map_sub, map_smul, hβA, hβB, smul_eq_mul]; ring
  have hus : us - α us • A = β us • B - J' w := by
    rw [e1, e2]; rw [hs]; module
  have hut : ut - α ut • A = β ut • B + w := by rw [hwdef]; module
  have hBB : omega0 B B = 0 := ka_om_self B
  have hJwB : omega0 (J' w) B = 0 := by rw [ka_om_anti, hB _ hPJw, neg_zero]
  refine ⟨e1, by linarith, ?_, ?_⟩
  · rw [hus, hut]
    simp only [ka_om_add_right, ka_om_sub_left, ka_om_smul_left, ka_om_smul_right,
      hBB, hB _ hPw, hJwB]
    rw [ka_om_anti (J' w) w]; ring
  · intro h1 h2 h3
    have hw0 : w = 0 := h3
    have hα : α ut = 0 := by linarith
    have hJ0 : J' w = 0 := by rw [hw0, map_zero]
    constructor
    · rw [hs, hJ0, h2, hα]; simp
    · have : ut = α ut • A + β ut • B + w := by rw [hwdef]; module
      rw [this, hα, h2, hw0]; simp

theorem ka_clm_complex_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (h1 : L 1 = 0) (hI : L Complex.I = 0) : L = 0 := by
  ext1 z
  have : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [this, map_add, map_smul, map_smul, h1, hI]; simp

theorem ka_cr {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
    dt (fun z => aCoord H (u z)) z = -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  set y := u z with hydef
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hz
  set r := scaleToS H y with hrdef
  set x := proj H y with hxdef
  have hxr : x = r • y := rfl
  have hx : x ∈ energySurface H := hHx
  have hyx : y = r⁻¹ • x := by rw [hxr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hc, hR1, hRH, hRw⟩ := ka_reeb_spec H hH x hx
  set R := reeb H x
  set D := fderiv ℝ H x x
  have hD : 0 < D := hH.2.2 x hx
  set α : V n →L[ℝ] ℝ := (r / (2 * D)) • fderiv ℝ H x with hαdef
  set β : V n →L[ℝ] ℝ := r • liouvilleCLM x with hβdef
  set A : V n := (2:ℝ) • y
  set B : V n := r⁻¹ • R
  have hLA : liouvilleCLM x A = 0 := by
    simp only [A, hyx, ka_liouvilleCLM_apply]
    unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring
  -- derivatives
  have hS' := ka_scale_hasFDerivAt H hH y hz
  have ha' : HasFDerivAt (aCoord H) α y := by
    have h1 := (hS'.log hr.ne').const_mul (-1/2 : ℝ)
    have : (fun y => (-1/2 : ℝ) * Real.log (scaleToS H y)) = aCoord H := by
      funext y; unfold aCoord; ring
    rw [this] at h1
    have heq : α = ((-1 / 2 : ℝ) • (scaleToS H y)⁻¹ • -(scaleToS H y ^ 2 /
        (fderiv ℝ H (proj H y)) (proj H y)) • fderiv ℝ H (proj H y)) := by
      ext1 v
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hrdef, ← hxdef]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      field_simp
      exact mul_comm _ _
    rw [heq]; exact h1
  have hp' : HasFDerivAt (proj H) (r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A)) y := by
    have h1 := hS'.smul (hasFDerivAt_id y)
    have heq : r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A) =
        scaleToS H y • ContinuousLinearMap.id ℝ (V n) +
        ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)).smulRight y := by
      ext1 v
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← hrdef, ← hxdef, smul_sub, smul_smul]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
      ring
    rw [heq]; exact h1
  set us := fderiv ℝ u z 1
  set ut := fderiv ℝ u z Complex.I
  have hdsa : ds (fun z => aCoord H (u z)) z = α us := by
    unfold ds; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdta : dt (fun z => aCoord H (u z)) z = α ut := by
    unfold dt; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdsw : ds (fun z => proj H (u z)) z = r • (us - α us • A) := by
    unfold ds; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdtw : dt (fun z => proj H (u z)) z = r • (ut - α ut • A) := by
    unfold dt; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hWgen : ∀ v, IsInXi H x (v - α v • A - β v • B) := by
    intro v
    simp only [hαdef, hβdef, ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, smul_eq_mul]
    constructor
    · unfold liouville
      rw [ka_om_sub_right, ka_om_sub_right]
      simp only [A, B, hyx, ka_om_smul_right]
      have h1 : omega0 x x = 0 := ka_om_self x
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h1, h2]; field_simp; ring
    · simp only [A, B, map_sub, map_smul, smul_eq_mul, hRH, hyx]
      field_simp; ring
  have key := ka_hol_abstract A B (IsInXi H x) (J x) α β hWgen
    (fun w hw => (hJ.2 x hx w w hw hw).1)
    (by
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hyx]
      field_simp
      rfl)
    (by simp only [hαdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hRH]; ring)
    (by
      simp only [hβdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hyx]
      unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring)
    (by
      simp only [hβdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply]
      unfold liouville; simp only [ka_om_smul_right]
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h2]; field_simp)
    (fun w hw => by
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, hw.2]; ring)
    (fun w hw => by
      simp only [hβdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hw.1]; ring)
    (fun w hw => by simp only [B]; rw [ka_om_smul_left, hRw w hw.2]; ring)
    us ut hhol
  obtain ⟨e1, e2, e3, e4⟩ := key
  set W := ut - α ut • A - β ut • B
  have hPW : IsInXi H x W := hWgen ut
  have hm : 0 ≤ omega0 W (J x W) := by
    by_cases h0 : W = 0
    · rw [h0, map_zero, ka_om_self]
    · exact ((hJ.2 x hx W W hPW hPW).2.2.1 h0).le
  have hLs : liouville x (r • (us - α us • A)) = β us := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  have hLt : liouville x (r • (ut - α ut • A)) = β ut := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  refine ⟨?_, ?_⟩
  · rw [hdsa, hdtw, hLt, e1]
  · rw [hdta, hdsw, hLs, e2]



namespace KAo
open FiniteEnergyPlane
variable {n : ℕ}

/-- `j0` as a continuous linear map. -/
noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := ka_j0_add, map_smul' := ka_j0_smul }

/-- `ω₀` as a continuous bilinear map. -/
noncomputable def omegaL : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

theorem omegaL_apply (u v : V n) : omegaL u v = omega0 u v := by
  simp [omegaL, omega0, dot, ContinuousLinearMap.sum_apply, j0L]

end KAo

namespace FiniteEnergyPlane

theorem ka_aCoord_differentiableAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    {y : V n} (hy : y ≠ 0) : DifferentiableAt ℝ (aCoord H) y := by
  have hr := (ka_scale_spec H hH y hy).1
  have hd : DifferentiableAt ℝ (scaleToS H) y :=
    (ka_scale_contDiffAt H hH y hy).differentiableAt (by simp)
  have : aCoord H = fun y => (-1 / 2 : ℝ) * Real.log (scaleToS H y) := by
    funext y; unfold aCoord; ring
  rw [this]
  exact (hd.log hr.ne').const_mul _

theorem ka_proj_differentiableAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    {y : V n} (hy : y ≠ 0) : DifferentiableAt ℝ (proj H) y := by
  have hd : DifferentiableAt ℝ (scaleToS H) y :=
    (ka_scale_contDiffAt H hH y hy).differentiableAt (by simp)
  have : proj H = fun y => scaleToS H y • y := rfl
  rw [this]
  exact hd.smul differentiableAt_id

/-- The real-linear map `(s, t) ↦ -2π (s + i t)`. -/
noncomputable def kaL : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π) : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I)

theorem kaL_apply (p : ℝ × ℝ) : kaL p = (-(2 * π) : ℝ) • ((p.1 : ℂ) + p.2 • Complex.I) := by
  simp [kaL]

theorem ka_cylEnd_eq (p : ℝ × ℝ) : cylEnd p.1 p.2 = Complex.exp (kaL p) := by
  rw [kaL_apply]
  simp only [cylEnd, cwLoop, zero_add]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  push_cast
  ring

theorem ka_cylEnd_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cylEnd p.1 p.2) (Complex.exp (kaL p) • kaL) p := by
  have : (fun p : ℝ × ℝ => cylEnd p.1 p.2) = fun p => Complex.exp (kaL p) := by
    funext p; exact ka_cylEnd_eq p
  rw [this]
  exact kaL.hasFDerivAt.cexp

theorem ka_cylEnd_mem {s : ℝ} (hs : 0 < s) (t : ℝ) : cylEnd s t ∈ ball (0 : ℂ) 1 \ {0} := by
  have hn : ‖cylEnd s t‖ = Real.exp (-(2 * π * s)) := by
    rw [show cylEnd s t = cylEnd (s, t).1 (s, t).2 from rfl, ka_cylEnd_eq, Complex.norm_exp,
      kaL_apply]
    simp
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, hn, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  · intro h0
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hn
    exact (Real.exp_pos _).ne' hn.symm

theorem fderiv_endA_eq_liouville_endW_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ {0}) u)
    (hu0 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, u z ≠ 0) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    DifferentiableAt ℝ (endA H u cylEnd) (s, t) ∧ DifferentiableAt ℝ (endW H u cylEnd) (s, t) ∧
      fderiv ℝ (endA H u cylEnd) (s, t) (1, 0) =
        liouville (endW H u cylEnd (s, t)) (fderiv ℝ (endW H u cylEnd) (s, t) (0, 1)) ∧
      fderiv ℝ (endA H u cylEnd) (s, t) (0, 1) =
        -liouville (endW H u cylEnd (s, t)) (fderiv ℝ (endW H u cylEnd) (s, t) (1, 0)) := by
  set p : ℝ × ℝ := (s, t)
  set ζ := cylEnd s t with hζ
  have hmem := ka_cylEnd_mem hs t
  have hy : u ζ ≠ 0 := hu0 ζ hmem
  obtain ⟨hdu, hhol⟩ := hu ζ hmem
  set a : ℂ → ℝ := fun z => aCoord H (u z) with ha
  set w : ℂ → V n := fun z => proj H (u z) with hw
  have hda : DifferentiableAt ℝ a ζ :=
    (ka_aCoord_differentiableAt H hH hy).comp ζ hdu
  have hdw : DifferentiableAt ℝ w ζ :=
    (ka_proj_differentiableAt H hH hy).comp ζ hdu
  have hE := ka_cylEnd_hasFDerivAt p
  have hEp : (fun p : ℝ × ℝ => cylEnd p.1 p.2) p = ζ := rfl
  have hA : HasFDerivAt (endA H u cylEnd) ((fderiv ℝ a ζ).comp (Complex.exp (kaL p) • kaL)) p := by
    have := (hEp ▸ hda.hasFDerivAt).comp p hE
    exact this
  have hW : HasFDerivAt (endW H u cylEnd) ((fderiv ℝ w ζ).comp (Complex.exp (kaL p) • kaL)) p := by
    have := (hEp ▸ hdw.hasFDerivAt).comp p hE
    exact this
  obtain ⟨cr1, cr2⟩ := ka_cr H hH J hJ u ζ hdu hy hhol
  set c : ℂ := Complex.exp (kaL p) * (-(2 * π) : ℝ) with hc
  have e10 : (Complex.exp (kaL p) • kaL) (1, 0) = c := by
    simp [kaL_apply, hc]
  have e01 : (Complex.exp (kaL p) • kaL) (0, 1) = Complex.I * c := by
    simp [kaL_apply, hc]; ring
  have dec : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ →L[ℝ] F) (z : ℂ),
      L z = z.re • L 1 + z.im • L Complex.I := by
    intro F _ _ L z
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hre : (Complex.I * c).re = -c.im := by simp
  have him : (Complex.I * c).im = c.re := by simp
  unfold ds dt at cr1 cr2
  have hwz : endW H u cylEnd p = w ζ := rfl
  refine ⟨hA.differentiableAt, hW.differentiableAt, ?_, ?_⟩
  · rw [hA.fderiv, hW.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      e10, e01, dec (fderiv ℝ a ζ) c, dec (fderiv ℝ w ζ) (Complex.I * c), hre, him, hwz]
    simp only [smul_eq_mul]
    rw [cr1, cr2]
    unfold liouville
    simp only [ka_om_add_right, ka_om_smul_right]
    ring
  · rw [hA.fderiv, hW.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      e10, e01, dec (fderiv ℝ a ζ) (Complex.I * c), dec (fderiv ℝ w ζ) c, hre, him, hwz]
    simp only [smul_eq_mul]
    rw [cr1, cr2]
    unfold liouville
    simp only [ka_om_add_right, ka_om_smul_right]
    ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane.N1
open FiniteEnergyPlane CauchyRiemannIndex

variable {n : ℕ}

/-- Matrices acting on `ℝ²ⁿ` as continuous linear maps. -/
noncomputable abbrev mE (A : Mat n) : Vec n →L[ℝ] Vec n :=
  Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℝ) A

lemma mE_apply (A : Mat n) (v : Vec n) : mE A v = Matrix.toEuclideanLin A v := rfl

lemma mE_JJ (v : Vec n) : mE (J₀ n) (mE (J₀ n) v) = -v := by
  have : mE (J₀ n * J₀ n) v = mE (J₀ n) (mE (J₀ n) v) := by simp [mE, map_mul]
  rw [← this, show J₀ n * J₀ n = -1 from Matrix.J_squared _ _]
  simp [mE, map_neg, map_one]

lemma mE_symm_apply (L : Vec n →L[ℝ] Vec n) :
    mE ((Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℝ)).symm L) = L := by
  simp [mE]

/-- The basis vector `eᵢ`. -/
noncomputable abbrev eb (i : Fin n ⊕ Fin n) : Vec n := EuclideanSpace.single i (1 : ℝ)

/-- A left inverse of a frame map: `v ↦ Σᵢ ω₀(Z(-J₀ eᵢ), v) eᵢ`. -/
noncomputable def Kinv (Zt : Vec n →L[ℝ] V n) : V n →L[ℝ] Vec n :=
  ∑ i, (KAo.omegaL (Zt (-(mE (J₀ n) (eb i))))).smulRight (eb i)

lemma sum_inner_single (b : Vec n) : ∑ i, (inner ℝ (eb i) b) • eb i = b := by
  have := (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).sum_repr' b
  simpa [eb] using this

lemma Kinv_left (Zt : Vec n →L[ℝ] V n)
    (hω : ∀ a b, omega0 (Zt a) (Zt b) = inner ℝ (Matrix.toEuclideanLin (J₀ n) a) b)
    (b : Vec n) : Kinv Zt (Zt b) = b := by
  simp only [Kinv, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, KAo.omegaL_apply, hω]
  conv_rhs => rw [← sum_inner_single b]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mE_apply, map_neg, mE_JJ, neg_neg]

lemma Kinv_contDiff : ContDiff ℝ ∞ (Kinv : (Vec n →L[ℝ] V n) → V n →L[ℝ] Vec n) := by
  unfold Kinv
  refine ContDiff.sum (fun i _ => ?_)
  have h1 : ContDiff ℝ ∞ (fun Zt : Vec n →L[ℝ] V n => KAo.omegaL (Zt (-(mE (J₀ n) (eb i))))) :=
    KAo.omegaL.contDiff.comp (contDiff_id.clm_apply contDiff_const)
  exact h1.smulRight contDiff_const

/-- The projection onto `ξ_w` along `w` and `R(w)`. -/
noncomputable def Pr (H : V n → ℝ) (w : V n) : V n →L[ℝ] V n :=
  ContinuousLinearMap.id ℝ (V n) - ((fderiv ℝ H w w)⁻¹ • fderiv ℝ H w).smulRight w -
    (liouvilleCLM w).smulRight (reeb H w)

lemma Pr_apply (H : V n → ℝ) (w v : V n) :
    Pr H w v = v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w := by
  simp [Pr, ka_liouvilleCLM_apply, div_eq_inv_mul]

lemma Pr_self (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (w : V n)
    (hw : w ∈ energySurface H) : Pr H w w = 0 := by
  have hD : 0 < fderiv ℝ H w w := hH.2.2 w hw
  rw [Pr_apply, div_self hD.ne', one_smul]
  unfold liouville; rw [ka_om_self]; simp

lemma Pr_reeb (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (w : V n)
    (hw : w ∈ energySurface H) : Pr H w (reeb H w) = 0 := by
  obtain ⟨_, h1, h2, _⟩ := ka_reeb_spec H hH w hw
  rw [Pr_apply, h1, h2]; simp

lemma Pr_xi (H : V n → ℝ) (w v : V n) (hv : IsInXi H w v) : Pr H w v = v := by
  rw [Pr_apply, hv.1, hv.2]; simp

lemma Pr_contDiffAt (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (w : V n)
    (hw : w ∈ energySurface H) : ContDiffAt ℝ ∞ (Pr H) w := by
  have hD : 0 < fderiv ℝ H w w := hH.2.2 w hw
  have hdH := ka_dH_contDiff H hH.1
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ H w w) w :=
    (hdH.clm_apply contDiff_id).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w => (fderiv ℝ H w w)⁻¹) w := h1.inv hD.ne'
  have h3 : ContDiffAt ℝ ∞ (fun w => ((fderiv ℝ H w w)⁻¹ • fderiv ℝ H w).smulRight w) w :=
    (h2.smul hdH.contDiffAt).smulRight contDiffAt_id
  have h4 : ContDiffAt ℝ ∞ (fun w => (liouvilleCLM w).smulRight (reeb H w)) w :=
    ka_liouvilleCLM_contDiff.contDiffAt.smulRight (ka_reeb_contDiffAt H hH w hw)
  exact (contDiffAt_const.sub h3).sub h4

lemma proj_mem (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0) :
    proj H y ∈ energySurface H := (ka_scale_spec H hH y hy).2

lemma proj_contDiffAt (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) {y : V n}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (proj H) y :=
  (ka_scale_contDiffAt H hH y hy).smul contDiffAt_id

lemma proj_of_mem (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) : proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx; simp at this
  have : scaleToS H x = 1 := ka_scale_unique H hH x hx0 1 one_pos (by rw [one_smul]; exact hx)
  simp [proj, this]

/-- `Dproj(x) v = v - (dH(x) v / dH(x) x) x` at `x ∈ S`. -/
lemma proj_hasFDerivAt_mem (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) :
    HasFDerivAt (proj H) (ContinuousLinearMap.id ℝ (V n) -
      ((fderiv ℝ H x x)⁻¹ • fderiv ℝ H x).smulRight x) x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx; simp at this
  have hs := ka_scale_hasFDerivAt H hH x hx0
  have h1 : scaleToS H x = 1 := ka_scale_unique H hH x hx0 1 one_pos (by rw [one_smul]; exact hx)
  have hp : proj H x = x := proj_of_mem H hH hx
  rw [hp, h1] at hs
  have h := hs.smul (hasFDerivAt_id x)
  rw [h1] at h
  have hD : fderiv ℝ H x x ≠ 0 := (hH.2.2 x hx).ne'
  have heq : ContinuousLinearMap.id ℝ (V n) - ((fderiv ℝ H x x)⁻¹ • fderiv ℝ H x).smulRight x =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (V n) +
        ((-((1 : ℝ) ^ 2 / fderiv ℝ H x x)) • fderiv ℝ H x).smulRight x := by
    ext1 v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, one_smul, smul_eq_mul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [heq]; exact h

end FiniteEnergyPlane.N1

namespace FiniteEnergyPlane

open N1

/-- At a point of `u`, the `ξ`-part of `∂ₛ(proj ∘ u)` is `-J` of the `ξ`-part of `∂ₜ(proj ∘ u)`. -/
theorem nx_xi_parts {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    Pr H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z 1) =
      -J (proj H (u z)) (Pr H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z Complex.I)) ∧
    IsInXi H (proj H (u z)) (Pr H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z Complex.I)) := by
  set y := u z with hydef
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hz
  set r := scaleToS H y with hrdef
  set x := proj H y with hxdef
  have hxr : x = r • y := rfl
  have hx : x ∈ energySurface H := hHx
  have hyx : y = r⁻¹ • x := by rw [hxr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hc, hR1, hRH, hRw⟩ := ka_reeb_spec H hH x hx
  set R := reeb H x
  set D := fderiv ℝ H x x
  have hD : 0 < D := hH.2.2 x hx
  set α : V n →L[ℝ] ℝ := (r / (2 * D)) • fderiv ℝ H x with hαdef
  set β : V n →L[ℝ] ℝ := r • liouvilleCLM x with hβdef
  set A : V n := (2:ℝ) • y
  set B : V n := r⁻¹ • R
  have hS' := ka_scale_hasFDerivAt H hH y hz
  have hp' : HasFDerivAt (proj H) (r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A)) y := by
    have h1 := hS'.smul (hasFDerivAt_id y)
    have heq : r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A) =
        scaleToS H y • ContinuousLinearMap.id ℝ (V n) +
        ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) •
          fderiv ℝ H (proj H y)).smulRight y := by
      ext1 v
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← hrdef, ← hxdef, smul_sub, smul_smul]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
      ring
    rw [heq]; exact h1
  set us := fderiv ℝ u z 1
  set ut := fderiv ℝ u z Complex.I
  have hdw : ∀ v : ℂ, fderiv ℝ (fun z => proj H (u z)) z v =
      r • (fderiv ℝ u z v - α (fderiv ℝ u z v) • A) := by
    intro v
    rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]
    rfl
  have hWgen : ∀ v, IsInXi H x (v - α v • A - β v • B) := by
    intro v
    simp only [hαdef, hβdef, ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, smul_eq_mul]
    constructor
    · unfold liouville
      rw [ka_om_sub_right, ka_om_sub_right]
      simp only [A, B, hyx, ka_om_smul_right]
      have h1 : omega0 x x = 0 := ka_om_self x
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h1, h2]; field_simp; ring
    · simp only [A, B, map_sub, map_smul, smul_eq_mul, hRH, hyx]
      field_simp; ring
  have hPA : Pr H x A = 0 := by
    show Pr H x ((2:ℝ) • y) = 0
    rw [hyx, map_smul, map_smul, Pr_self H hH x hx, smul_zero, smul_zero]
  have hPB : Pr H x B = 0 := by
    show Pr H x (r⁻¹ • reeb H x) = 0
    rw [map_smul, Pr_reeb H hH x hx, smul_zero]
  set Wt := ut - α ut • A - β ut • B with hWt
  have hPWt : IsInXi H x Wt := hWgen ut
  have hJWt : IsInXi H x (J x Wt) := (hJ.2 x hx Wt Wt hPWt hPWt).1
  have hholx : us + (α ut • B - β ut • A + J x Wt) = 0 := hhol
  clear_value A B
  have hPus : Pr H x us = -J x Wt := by
    have hs : us = -(α ut • B - β ut • A + J x Wt) := eq_neg_of_add_eq_zero_left hholx
    rw [hs, map_neg, map_add, map_sub, map_smul, map_smul, hPA, hPB, Pr_xi H x _ hJWt]
    simp
  have hPut : Pr H x ut = Wt := by
    have : ut = Wt + α ut • A + β ut • B := by rw [hWt]; abel
    rw [this, map_add, map_add, map_smul, map_smul, hPA, hPB, Pr_xi H x _ hPWt]
    simp
  have ha : Pr H x (fderiv ℝ (fun z => proj H (u z)) z 1) = r • -J x Wt := by
    rw [hdw, map_smul, map_sub, map_smul, hPA, smul_zero, sub_zero]
    exact congrArg (r • ·) hPus
  have hb : Pr H x (fderiv ℝ (fun z => proj H (u z)) z Complex.I) = r • Wt := by
    rw [hdw, map_smul, map_sub, map_smul, hPA, smul_zero, sub_zero]
    exact congrArg (r • ·) hPut
  refine ⟨?_, ?_⟩
  · rw [ha, hb, map_smul, smul_neg]
  · rw [hb]
    exact ⟨by rw [← ka_liouvilleCLM_apply, map_smul, ka_liouvilleCLM_apply, hPWt.1, smul_zero],
      by rw [map_smul, hPWt.2, smul_zero]⟩

theorem xiPart_dbar_endW_eq_zero_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let w := endW H u cylEnd (s, t)
    let πw : V n → V n := fun v =>
      v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w
    πw (fderiv ℝ (endW H u cylEnd) (s, t) (1, 0)) +
      J w (πw (fderiv ℝ (endW H u cylEnd) (s, t) (0, 1))) = 0 := by
  intro w πw
  have hπ : ∀ v, πw v = Pr H w v := fun v => (Pr_apply H w v).symm
  simp only [hπ]
  set p : ℝ × ℝ := (s, t)
  set ζ := cylEnd s t with hζ
  have hmem := ka_cylEnd_mem hs t
  obtain ⟨_, hu0, hhol, _⟩ := hu
  have hy : u ζ ≠ 0 := hu0 ζ hmem
  obtain ⟨hdu, hdbar⟩ := hhol ζ hmem
  set wf : ℂ → V n := fun z => proj H (u z) with hwf
  have hdw : DifferentiableAt ℝ wf ζ := (ka_proj_differentiableAt H hH hy).comp ζ hdu
  have hE := ka_cylEnd_hasFDerivAt p
  have hEp : (fun p : ℝ × ℝ => cylEnd p.1 p.2) p = ζ := rfl
  have hW : HasFDerivAt (endW H u cylEnd) ((fderiv ℝ wf ζ).comp (Complex.exp (kaL p) • kaL)) p := by
    have := (hEp ▸ hdw.hasFDerivAt).comp p hE
    exact this
  set c : ℂ := Complex.exp (kaL p) * (-(2 * π) : ℝ) with hc
  have e10 : (Complex.exp (kaL p) • kaL) (1, 0) = c := by simp [kaL_apply, hc]
  have e01 : (Complex.exp (kaL p) • kaL) (0, 1) = Complex.I * c := by
    simp [kaL_apply, hc]; ring
  have dec : ∀ (L : ℂ →L[ℝ] V n) (z : ℂ), L z = z.re • L 1 + z.im • L Complex.I := by
    intro L z
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hre : (Complex.I * c).re = -c.im := by simp
  have him : (Complex.I * c).im = c.re := by simp
  have hwz : w = wf ζ := rfl
  obtain ⟨hab, hbξ⟩ := nx_xi_parts H hH J hJ u ζ hdu hy hdbar
  have hwS : wf ζ ∈ energySurface H := proj_mem H hH hy
  have hJJ : J (wf ζ) (J (wf ζ) (Pr H (wf ζ) (fderiv ℝ wf ζ Complex.I))) =
      -Pr H (wf ζ) (fderiv ℝ wf ζ Complex.I) := (hJ.2 _ hwS _ _ hbξ hbξ).2.1
  rw [hW.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e10, e01,
    dec (fderiv ℝ wf ζ) c, dec (fderiv ℝ wf ζ) (Complex.I * c), hre, him, hwz]
  simp only [map_add, map_smul]
  rw [show (fderiv ℝ wf ζ) 1 = fderiv ℝ (fun z => proj H (u z)) ζ 1 from rfl, hab, map_neg, hJJ]
  module

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Abstract identity: if `g(z) ∂ₜw = A(z) g(z) ∂ₛw` near `z` with `A(z)² = -1`, then
`h = g ∂ₛw` satisfies `∂ₛh + A ∂ₜh = A ((∂ₜg) ∂ₛw - (∂ₛg) ∂ₜw + (∂ₛA) h)` at `z`. -/
theorem dz_dbar_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℂ → E) (g A : ℂ → E →L[ℝ] E) (z : ℂ)
    (hw : ContDiffAt ℝ ∞ w z) (hg : DifferentiableAt ℝ g z) (hA : DifferentiableAt ℝ A z)
    (hA2 : (A z).comp (A z) = -ContinuousLinearMap.id ℝ E)
    (hev : ∀ᶠ y in 𝓝 z, g y (fderiv ℝ w y Complex.I) = A y (g y (fderiv ℝ w y 1))) :
    fderiv ℝ (fun y => g y (fderiv ℝ w y 1)) z 1 +
        A z (fderiv ℝ (fun y => g y (fderiv ℝ w y 1)) z Complex.I) =
      A z ((fderiv ℝ g z Complex.I) (fderiv ℝ w z 1) - (fderiv ℝ g z 1) (fderiv ℝ w z Complex.I) +
        (fderiv ℝ A z 1) (g z (fderiv ℝ w z 1))) := by
  have hDw : DifferentiableAt ℝ (fderiv ℝ w) z :=
    (hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ w) z
  have hsymm : ∀ a b : ℂ, D2 a b = D2 b a := by
    intro a b
    exact (hw.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) a b
  have hc : ∀ v : ℂ, HasFDerivAt (fun y => fderiv ℝ w y v) (D2.flip v) z := by
    intro v
    have := hDw.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have hh : ∀ v : ℂ, HasFDerivAt (fun y => g y (fderiv ℝ w y v))
      ((g z).comp (D2.flip v) + (fderiv ℝ g z).flip (fderiv ℝ w z v)) z :=
    fun v => hg.hasFDerivAt.clm_apply (hc v)
  set h : ℂ → E := fun y => g y (fderiv ℝ w y 1) with hdef
  have hAh : HasFDerivAt (fun y => A y (h y))
      ((A z).comp (fderiv ℝ h z) + (fderiv ℝ A z).flip (h z)) z :=
    hA.hasFDerivAt.clm_apply (hh 1).differentiableAt.hasFDerivAt
  have heq : fderiv ℝ (fun y => g y (fderiv ℝ w y Complex.I)) z =
      fderiv ℝ (fun y => A y (h y)) z :=
    have hev' : (fun y => g y (fderiv ℝ w y Complex.I)) =ᶠ[𝓝 z] fun y => A y (h y) := hev
    hev'.fderiv_eq
  rw [(hh Complex.I).fderiv, hAh.fderiv] at heq
  have e1 := congrArg (fun L => L 1) heq
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply] at e1
  have hfh : fderiv ℝ h z = (g z).comp (D2.flip 1) + (fderiv ℝ g z).flip (fderiv ℝ w z 1) :=
    (hh 1).fderiv
  have hAA : ∀ v, A z (A z v) = -v := fun v => by
    have := congrArg (fun L => L v) hA2; simpa using this
  rw [hfh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [hfh] at e1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply] at e1
  -- e1 : g (D2 1 I) + Dg_1 (∂ₜw) = A (g (D2 1 1) + Dg_1 ∂ₛw) + DA_1 h
  -- goal: g (D2 1 1) + Dg_1 ∂ₛw + A (g (D2 I 1) + Dg_I ∂ₛw) = A (Dg_I ∂ₛw - Dg_1 ∂ₜw + DA_1 h)
  have hs : g z (D2 Complex.I 1) = g z (D2 1 Complex.I) := by rw [hsymm]
  rw [hs, show g z (D2 1 Complex.I) = A z (g z (D2 1 1) + (fderiv ℝ g z 1) (fderiv ℝ w z 1)) +
      (fderiv ℝ A z 1) (h z) - (fderiv ℝ g z 1) (fderiv ℝ w z Complex.I) by rw [← e1]; abel]
  simp only [map_add, map_sub, hAA]
  abel

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open N1

/-- On `ξ_{proj y}`, `J̃(y)` acts as `J(proj y)`. -/
theorem dz_jtilde_xi {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n) (y v : V n)
    (hv : IsInXi H (proj H y) v) : Jtilde H J y v = J (proj H y) v := by
  unfold Jtilde
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ka_liouvilleCLM_apply, hv.1, hv.2]

theorem dz_bil_bound {n : ℕ} (P : V n →L[ℝ] V n →L[ℝ] V n) (x y k k' : V n)
    (hkk : P k' k = P k k') :
    ‖P (y + k') (x + k) - P (x + k) (y + k')‖ ≤
      ‖P‖ * (2 * ‖y‖ * ‖x‖ + 2 * ‖y‖ * ‖k‖ + 2 * ‖k'‖ * ‖x‖) := by
  have he : P (y + k') (x + k) - P (x + k) (y + k') =
      (P y x + P y k + P k' x) - (P x y + P x k' + P k y) := by
    simp only [map_add, ContinuousLinearMap.add_apply]
    rw [hkk]; abel
  rw [he]
  have b : ∀ a b : V n, ‖P a b‖ ≤ ‖P‖ * ‖a‖ * ‖b‖ := fun a b => P.le_opNorm₂ a b
  have := b y x; have := b y k; have := b k' x; have := b x y; have := b x k'; have := b k y
  calc _ ≤ ‖P y x + P y k + P k' x‖ + ‖P x y + P x k' + P k y‖ := norm_sub_le _ _
    _ ≤ (‖P y x‖ + ‖P y k‖ + ‖P k' x‖) + (‖P x y‖ + ‖P x k'‖ + ‖P k y‖) :=
        add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    _ ≤ _ := by nlinarith

/-- The `ξ`-part `ζ = π_w ∂ₛw` of a `J̃`-holomorphic plane satisfies a local linear
Cauchy–Riemann inequality with respect to `J̃(u)`. -/
theorem norm_dbar_xiPart_le_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u) (z₀ : ℂ) :
    let ζ : ℂ → V n := fun z =>
      let w := proj H (u z)
      let v := fderiv ℝ (fun z => proj H (u z)) z 1
      v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ ρ,
      ‖fderiv ℝ ζ z 1 + Jtilde H J (u z) (fderiv ℝ ζ z Complex.I)‖ ≤ M * ‖ζ z‖ := by
  intro ζ
  obtain ⟨hJt, hprojs, -, hspec, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set W : ℂ → V n := fun z => proj H (u z) with hWdef
  set g : ℂ → V n →L[ℝ] V n := fun z => Pr H (W z) with hgdef
  set A : ℂ → V n →L[ℝ] V n := fun z => Jtilde H J (u z) with hAdef
  have hζ : ζ = fun z => g z (fderiv ℝ W z 1) := by
    funext z; exact (Pr_apply H _ _).symm
  have hWS : ∀ z, W z ∈ energySurface H := fun z => proj_mem H hH (hu0 z)
  have hWs : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun z =>
    (proj_contDiffAt H hH (hu0 z)).comp z hu.contDiffAt
  have hAs : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun z =>
    ((hJt.2.1.contDiffAt (isOpen_ne.mem_nhds (hu0 z)))).comp z hu.contDiffAt
  have hA2 : ∀ z, (A z).comp (A z) = -ContinuousLinearMap.id ℝ (V n) :=
    fun z => hJt.2.2 _ (hu0 z)
  have hAA : ∀ z v, A z (A z v) = -v := fun z v => by
    have := congrArg (fun L => L v) (hA2 z); simpa using this
  have hPr : ∀ z, ContDiffAt ℝ ∞ (Pr H) (W z) := fun z => Pr_contDiffAt H hH _ (hWS z)
  have hgd : ∀ z, HasFDerivAt g ((fderiv ℝ (Pr H) (W z)).comp (fderiv ℝ W z)) z := fun z =>
    ((hPr z).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hWs.differentiable (by simp)) z).hasFDerivAt
  -- `dH(w) ∂w = 0`
  have hdH : ∀ z d, fderiv ℝ H (W z) (fderiv ℝ W z d) = 0 := by
    intro z d
    have hc : (H ∘ W) = fun _ => (1 : ℝ) := by funext y; exact hWS y
    have h1 : HasFDerivAt (H ∘ W) ((fderiv ℝ H (W z)).comp (fderiv ℝ W z)) z :=
      ((hH.1.differentiable (by simp)) (W z)).hasFDerivAt.comp z
        ((hWs.differentiable (by simp)) z).hasFDerivAt
    rw [hc] at h1
    have := congrArg (fun L => L d) (h1.unique (hasFDerivAt_const (1 : ℝ) z))
    simpa using this
  -- the `ξ`-relation `π ∂ₜw = J̃(u) π ∂ₛw`
  have hrel : ∀ z, g z (fderiv ℝ W z Complex.I) = A z (g z (fderiv ℝ W z 1)) := by
    intro z
    obtain ⟨hdu, hd0⟩ := hhol z (Set.mem_univ z)
    obtain ⟨h1, hη⟩ := nx_xi_parts H hH J hJ u z hdu (hu0 z) hd0
    set η := Pr H (W z) (fderiv ℝ W z Complex.I)
    obtain ⟨hJη, hJJ, -, -⟩ := hJ.2 (W z) (hWS z) η η hη hη
    have hζx : IsInXi H (proj H (u z)) (-(J (W z) η)) := by
      refine ⟨?_, ?_⟩
      · rw [← ka_liouvilleCLM_apply, map_neg, ka_liouvilleCLM_apply]
        exact neg_eq_zero.2 hJη.1
      · rw [map_neg, hJη.2, neg_zero]
    change η = Jtilde H J (u z) (Pr H (W z) (fderiv ℝ W z 1))
    rw [show Pr H (W z) (fderiv ℝ W z 1) = -(J (W z) η) from h1, dz_jtilde_xi H J _ _ hζx]
    rw [map_neg, show proj H (u z) = W z from rfl, hJJ, neg_neg]
  -- the non-`ξ` parts are multiples of the Reeb vector
  have hk : ∀ z d, fderiv ℝ W z d - g z (fderiv ℝ W z d) =
      liouville (W z) (fderiv ℝ W z d) • reeb H (W z) := by
    intro z d
    simp only [hgdef, Pr_apply, hdH z d, zero_div, zero_smul, sub_zero]
    abel
  -- continuity of the coefficients
  have hDWc : Continuous (fderiv ℝ W) := hWs.continuous_fderiv (by simp)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => (hgd z).continuousAt
  have hζc : Continuous ζ := by
    rw [hζ]; exact hgc.clm_apply (Continuous.clm_apply hDWc
      (continuous_const : Continuous fun _ : ℂ => (1 : ℂ)))
  have hPc : ContinuousAt (fun z => fderiv ℝ (Pr H) (W z)) z₀ :=
    ((hPr z₀).fderiv_right (m := 0) (by simp)).continuousAt.comp hWs.continuous.continuousAt
  have hDAc : Continuous (fderiv ℝ A) := hAs.continuous_fderiv (by simp)
  set c : ℂ → ℝ := fun z => ‖A z‖ * (‖fderiv ℝ (Pr H) (W z)‖ *
      (2 * ‖A z‖ * ‖ζ z‖ + 2 * ‖A z‖ * ‖fderiv ℝ W z 1 - ζ z‖ +
        2 * ‖fderiv ℝ W z Complex.I - A z (ζ z)‖) + ‖fderiv ℝ A z‖) with hcdef
  have hcc : ContinuousAt c z₀ := by
    have hA' := hAs.continuous.continuousAt (x := z₀)
    have hζ' := hζc.continuousAt (x := z₀)
    have hW1 := (Continuous.clm_apply hDWc
      (continuous_const : Continuous fun _ : ℂ => (1 : ℂ))).continuousAt (x := z₀)
    have hWI := (Continuous.clm_apply hDWc
      (continuous_const : Continuous fun _ : ℂ => Complex.I)).continuousAt (x := z₀)
    have t1 : ContinuousAt (fun z => 2 * ‖A z‖ * ‖ζ z‖) z₀ :=
      (continuousAt_const.mul hA'.norm).mul hζ'.norm
    have t2 : ContinuousAt (fun z => 2 * ‖A z‖ * ‖fderiv ℝ W z 1 - ζ z‖) z₀ :=
      (continuousAt_const.mul hA'.norm).mul (hW1.sub hζ').norm
    have t3 : ContinuousAt (fun z => 2 * ‖fderiv ℝ W z Complex.I - A z (ζ z)‖) z₀ :=
      continuousAt_const.mul (hWI.sub (hA'.clm_apply hζ')).norm
    have t4 : ContinuousAt (fun z => ‖fderiv ℝ A z‖) z₀ :=
      ContinuousAt.norm (f := fun z => fderiv ℝ A z) (hDAc.continuousAt (x := z₀))
    have t0 : ContinuousAt (fun z => ‖fderiv ℝ (Pr H) (W z)‖) z₀ :=
      ContinuousAt.norm (f := fun z => fderiv ℝ (Pr H) (W z)) hPc
    have tA : ContinuousAt (fun z => ‖A z‖) z₀ := ContinuousAt.norm (f := A) hA'
    exact tA.mul ((t0.mul ((t1.add t2).add t3)).add t4)
  have hev : ∀ᶠ z in 𝓝 z₀, c z ≤ c z₀ + 1 :=
    hcc.eventually (ge_mem_nhds (lt_add_one (c z₀)))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨ρ, hρ, c z₀ + 1, fun z hz => ?_⟩
  have hcz : c z ≤ c z₀ + 1 := hρs hz
  -- pointwise identity
  have hid := dz_dbar_identity W g A z hWs.contDiffAt (hgd z).differentiableAt
    ((hAs.differentiable (by simp)) z) (hA2 z) (Eventually.of_forall hrel)
  have hζz : ζ z = g z (fderiv ℝ W z 1) := by rw [hζ]
  rw [← hζ, ← hζz, (hgd z).fderiv] at hid
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at hid
  change fderiv ℝ ζ z 1 + A z (fderiv ℝ ζ z Complex.I) = _ at hid
  change ‖fderiv ℝ ζ z 1 + A z (fderiv ℝ ζ z Complex.I)‖ ≤ _
  rw [hid]
  set P := fderiv ℝ (Pr H) (W z)
  set x := ζ z
  set s1 := fderiv ℝ W z 1
  set s2 := fderiv ℝ W z Complex.I
  have hk1 : s1 - x = liouville (W z) s1 • reeb H (W z) := by rw [hζz]; exact hk z 1
  have hk2 : s2 - A z x = liouville (W z) s2 • reeb H (W z) := by
    rw [hζz, ← hrel z]; exact hk z Complex.I
  have hkk : P (s2 - A z x) (s1 - x) = P (s1 - x) (s2 - A z x) := by
    rw [hk1, hk2]; simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, mul_comm]
  have hX := dz_bil_bound P x (A z x) (s1 - x) (s2 - A z x) hkk
  rw [add_sub_cancel, add_sub_cancel] at hX
  have hAx : ‖A z x‖ ≤ ‖A z‖ * ‖x‖ := (A z).le_opNorm x
  have hDA : ‖fderiv ℝ A z 1 x‖ ≤ ‖fderiv ℝ A z‖ * ‖x‖ := by
    calc _ ≤ ‖fderiv ℝ A z 1‖ * ‖x‖ := (fderiv ℝ A z 1).le_opNorm x
      _ ≤ (‖fderiv ℝ A z‖ * ‖(1 : ℂ)‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ A z).le_opNorm 1) (norm_nonneg _)
      _ = _ := by rw [norm_one, mul_one]
  have hxn := norm_nonneg x
  have hPn := norm_nonneg P
  have hAn := norm_nonneg (A z)
  have hX' : ‖P s2 s1 - P s1 s2‖ ≤ ‖P‖ * (2 * ‖A z‖ * ‖x‖ + 2 * ‖A z‖ * ‖s1 - x‖ +
      2 * ‖s2 - A z x‖) * ‖x‖ := by
    refine hX.trans ?_
    have := norm_nonneg (s1 - x)
    have := norm_nonneg (s2 - A z x)
    have h3 : ‖A z x‖ * ‖x‖ ≤ ‖A z‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hAx hxn
    have h4 : ‖A z x‖ * ‖s1 - x‖ ≤ ‖A z‖ * ‖x‖ * ‖s1 - x‖ :=
      mul_le_mul_of_nonneg_right hAx (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h3 hPn, mul_le_mul_of_nonneg_left h4 hPn]
  calc ‖A z (P s2 s1 - P s1 s2 + fderiv ℝ A z 1 x)‖
      ≤ ‖A z‖ * ‖P s2 s1 - P s1 s2 + fderiv ℝ A z 1 x‖ := (A z).le_opNorm _
    _ ≤ ‖A z‖ * (‖P‖ * (2 * ‖A z‖ * ‖x‖ + 2 * ‖A z‖ * ‖s1 - x‖ + 2 * ‖s2 - A z x‖) * ‖x‖ +
        ‖fderiv ℝ A z‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hX' hDA)) hAn
    _ = c z * ‖x‖ := by simp only [hcdef]; ring
    _ ≤ (c z₀ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hcz hxn

end FiniteEnergyPlane

namespace FiniteEnergyPlane

lemma c1x_xiCoordC_eq (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v =
      ((HryniewiczCriterion.omega0 v (HryniewiczCriterion.xiFrame2 H x) : ℝ) : ℂ) +
        ((HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) v : ℝ) : ℂ) *
          Complex.I := by
  have hc : xiCoordC H x v =
      ⟨HryniewiczCriterion.omega0 v (HryniewiczCriterion.xiFrame2 H x),
        HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) v⟩ := rfl
  rw [hc]
  apply Complex.ext <;> simp

/-- `xiCoordC H x` is real-linear. -/
lemma c1x_xiCoordC_add_smul (H : V 1 → ℝ) (x v v' : V 1) (a b : ℝ) :
    xiCoordC H x (a • v + b • v') = a * xiCoordC H x v + b * xiCoordC H x v' := by
  simp only [c1x_xiCoordC_eq, HryniewiczCriterion.omega0, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

lemma c1x_xiCoordC_zero (H : V 1 → ℝ) (x : V 1) : xiCoordC H x 0 = 0 := by
  simp [c1x_xiCoordC_eq, HryniewiczCriterion.omega0]

lemma c1x_omega0_continuous :
    Continuous (fun p : HryniewiczCriterion.R4 × HryniewiczCriterion.R4 =>
      HryniewiczCriterion.omega0 p.1 p.2) := by
  unfold HryniewiczCriterion.omega0
  fun_prop

lemma c1x_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open N1

/-- A real function continuous at `z₀` that vanishes at `z₀ + t` for small `t > 0` vanishes at
`z₀`. -/
lemma c1_eq_zero_of_right (φ : ℂ → ℝ) (z₀ : ℂ) (hφ : ContinuousAt φ z₀) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → φ (z₀ + t) = 0) : φ z₀ = 0 := by
  have hT : Tendsto (fun t : ℝ => z₀ + (t : ℂ)) (𝓝[>] 0) (𝓝 z₀) := by
    have : Tendsto (fun t : ℝ => z₀ + (t : ℂ)) (𝓝 0) (𝓝 (z₀ + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => φ (z₀ + t)) (𝓝[>] 0) (𝓝 (φ z₀)) := hφ.tendsto.comp hT
  have h2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] 0] fun t => φ (z₀ + t) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht => (h t ht.1 ht.2).symm
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' h2)

theorem exists_ball_piDs_eq_zero_or_isolated_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U)
    (hu0 : ∀ z ∈ U, u z ≠ 0) (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ r > (0 : ℝ), ball z₀ r ⊆ U ∧
      ((∀ z ∈ ball z₀ r, piDs H u z = 0) ∨
        ((∀ z ∈ ball z₀ r, z ≠ z₀ → piDs H u z ≠ 0) ∧
          (piDs H u z₀ = 0 → ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z₀ m))) := by
  obtain ⟨hJt, -, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set W : ℂ → V 1 := fun z => proj H (u z) with hWdef
  set A : ℂ → V 1 →L[ℝ] V 1 := fun z => Jtilde H J (u z) with hAdef
  set ζ : ℂ → V 1 := fun z =>
      let w := proj H (u z)
      let v := fderiv ℝ (fun z => proj H (u z)) z 1
      v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w with hζdef
  have hζPr : ∀ z, ζ z = Pr H (W z) (fderiv ℝ W z 1) := fun z => (Pr_apply H _ _).symm
  have hWS : ∀ z ∈ U, W z ∈ energySurface H := fun z hz => proj_mem H hH (hu0 z hz)
  have hus : ∀ z ∈ U, ContDiffAt ℝ ∞ u z := fun z hz => hu.contDiffAt (hU.mem_nhds hz)
  have hWs : ∀ z ∈ U, ContDiffAt ℝ ∞ W z := fun z hz =>
    (proj_contDiffAt H hH (hu0 z hz)).comp z (hus z hz)
  have hAs : ∀ z ∈ U, ContDiffAt ℝ ∞ A z := fun z hz =>
    ((hJt.2.1.contDiffAt (isOpen_ne.mem_nhds (hu0 z hz)))).comp z (hus z hz)
  have hζs : ∀ z ∈ U, ContDiffAt ℝ ∞ ζ z := by
    intro z hz
    have h1 : ContDiffAt ℝ ∞ (fun y => Pr H (W y)) z :=
      (Pr_contDiffAt H hH _ (hWS z hz)).comp z (hWs z hz)
    have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ W y 1) z :=
      ((hWs z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have : ζ = fun y => Pr H (W y) (fderiv ℝ W y 1) := funext hζPr
    rw [this]
    exact h1.clm_apply h2
  -- `dH(w) ∂w = 0`, so `ζ` is the `piXi`-part and lies in `ξ`
  have hdH : ∀ z ∈ U, ∀ d, fderiv ℝ H (W z) (fderiv ℝ W z d) = 0 := by
    intro z hz d
    have hc : (H ∘ W) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => hWS y hy
    have h1 : HasFDerivAt (H ∘ W) ((fderiv ℝ H (W z)).comp (fderiv ℝ W z)) z :=
      ((hH.1.differentiable (by simp)) (W z)).hasFDerivAt.comp z
        ((hWs z hz).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (H ∘ W) (0 : ℂ →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq hc
    have := congrArg (fun L => L d) (h1.unique h2)
    simpa using this
  have hpiDs : ∀ z ∈ U, piDs H u z = xiCoordC H (W z) (ζ z) := by
    intro z hz
    simp only [piDs, piXi, ds, hζdef]
    rw [show fderiv ℝ H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z 1) = 0 from
      hdH z hz 1, zero_div, zero_smul, sub_zero]
  have hζxi : ∀ z ∈ U, IsInXi H (W z) (ζ z) := by
    intro z hz
    obtain ⟨hdu, hd0⟩ := hhol z hz
    obtain ⟨h1, hη⟩ := nx_xi_parts H hH J hJ u z hdu (hu0 z hz) hd0
    obtain ⟨hJη, -, -, -⟩ := hJ.2 (W z) (hWS z hz) _ _ hη hη
    rw [hζPr z]
    change IsInXi H (W z) (Pr H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z 1))
    rw [h1]
    refine ⟨?_, ?_⟩
    · rw [← ka_liouvilleCLM_apply, map_neg, ka_liouvilleCLM_apply]
      exact neg_eq_zero.2 hJη.1
    · rw [map_neg, hJη.2, neg_zero]
  -- the linear Cauchy–Riemann inequality and the factorization
  obtain ⟨ρ, hρ, hρU, M, hM⟩ := norm_dbar_xiPart_le_on H hH J hJ U hU u hu hu0 hhol z₀ hz₀
  have hn : Module.finrank ℝ (V 1) = 2 * 2 := by simp
  obtain ⟨ε, hε, hερ, Θ, f, hΘc, hΘb, hf, hζf⟩ :=
    JHolomorphic.exists_factorization_of_norm_dbar_le 2 hn A (ball z₀ ρ) isOpen_ball
      (fun z hz => (hAs z (hρU hz)).contDiffWithinAt)
      (fun z hz => hJt.2.2 _ (hu0 z (hρU hz))) ζ
      (fun z hz => (hζs z (hρU hz)).contDiffWithinAt) M hM z₀ (mem_ball_self hρ)
  have hεU : ball z₀ ε ⊆ U := hερ.trans hρU
  have hfa : AnalyticAt ℂ f z₀ := hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hε))
  by_cases h0 : ∀ᶠ z in 𝓝 z₀, f z = 0
  · -- `piDs ≡ 0` near `z₀`
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (isOpen_ball.mem_nhds
      (mem_ball_self hε)))
    refine ⟨min r ε, lt_min hr hε, (ball_subset_ball (min_le_right _ _)).trans hεU,
      Or.inl fun z hz => ?_⟩
    obtain ⟨hfz, hzε⟩ := hrs z (ball_subset_ball (min_le_left _ _) hz)
    rw [hpiDs z (hεU hzε), hζf z hzε, hfz, map_zero, c1x_xiCoordC_zero]
  · obtain ⟨m, g, hga, hg0, hfg⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.2 h0
    obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff_ball.1
      ((hfg.and hga.eventually_analyticAt).and (isOpen_ball.mem_nhds (mem_ball_self hε)))
    set R := min r₁ ε with hRdef
    have hR : 0 < R := lt_min hr₁ hε
    have hRε : ball z₀ R ⊆ ball z₀ ε := ball_subset_ball (min_le_right _ _)
    have hRr : ball z₀ R ⊆ ball z₀ r₁ := ball_subset_ball (min_le_left _ _)
    set e : ℂ → V 1 := fun z => Θ z (g z) with hedef
    set p : ℂ → ℂ := fun z => xiCoordC H (W z) (e z) with hpdef
    set q : ℂ → ℂ := fun z => xiCoordC H (W z) (A z (e z)) with hqdef
    -- `ζ = Re(w) e + Im(w) J̃ e` with `w = (z - z₀)^m`
    have hζe : ∀ z ∈ ball z₀ R, ζ z = ((z - z₀) ^ m).re • e z + ((z - z₀) ^ m).im • A z (e z) := by
      intro z hz
      have hzε := hRε hz
      rw [hζf z hzε, ((hr₁s z (hRr hz)).1).1]
      set w := (z - z₀) ^ m
      have hw : w • g z = ((w.re : ℝ) : ℂ) • g z + ((w.im : ℝ) : ℂ) • (Complex.I • g z) := by
        rw [smul_smul, ← add_smul]
        congr 1
        exact (Complex.re_add_im w).symm
      rw [hw, map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul,
        ((hΘb z (ball_subset_closedBall hzε)).2 (g z))]
    have hFpq : ∀ z ∈ ball z₀ R, piDs H u z =
        (((z - z₀) ^ m).re : ℂ) * p z + (((z - z₀) ^ m).im : ℂ) * q z := by
      intro z hz
      rw [hpiDs z (hεU (hRε hz)), hζe z hz, c1x_xiCoordC_add_smul]
    -- continuity of `p`, `q`
    have hcont : ∀ z ∈ ball z₀ R, ContinuousAt W z ∧ ContinuousAt e z ∧ ContinuousAt A z := by
      intro z hz
      have hzε := hRε hz
      have hzU := hεU hzε
      refine ⟨(hWs z hzU).continuousAt, ?_, (hAs z hzU).continuousAt⟩
      have hΘz : ContinuousAt Θ z :=
        (hΘc.continuousAt (closedBall_mem_nhds_of_mem hzε))
      exact hΘz.clm_apply ((hr₁s z (hRr hz)).1.2).continuousAt
    have hpc : ContinuousOn p (ball z₀ R) := fun z hz =>
      (continuousAt_xiCoordC H hH (hcont z hz).1 (hcont z hz).2.1
        (hWS z (hεU (hRε hz)))).continuousWithinAt
    have hqc : ContinuousOn q (ball z₀ R) := fun z hz =>
      (continuousAt_xiCoordC H hH (hcont z hz).1 ((hcont z hz).2.2.clm_apply
        (hcont z hz).2.1) (hWS z (hεU (hRε hz)))).continuousWithinAt
    -- `e(z₀) ∈ ξ` and `e(z₀) ≠ 0`
    have hz₀R : z₀ ∈ ball z₀ R := mem_ball_self hR
    have he0 : e z₀ ≠ 0 := by
      intro h
      apply hg0
      apply (hΘb z₀ (mem_closedBall_self hε.le)).1.1
      rw [map_zero]; exact h
    have hexi : IsInXi H (W z₀) (e z₀) := by
      have hsub : ∀ t : ℝ, 0 < t → t < R → IsInXi H (W (z₀ + t)) (e (z₀ + t)) := by
        intro t ht htR
        have hz : z₀ + t ∈ ball z₀ R := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht]
          exact htR
        have h1 := hζe _ hz
        rw [add_sub_cancel_left, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, add_zero] at h1
        have hx := hζxi _ (hεU (hRε hz))
        rw [h1] at hx
        have htm : t ^ m ≠ 0 := pow_ne_zero _ ht.ne'
        refine ⟨?_, ?_⟩
        · have := hx.1
          rw [← ka_liouvilleCLM_apply, map_smul, ka_liouvilleCLM_apply, smul_eq_mul,
            mul_eq_zero] at this
          exact this.resolve_left htm
        · have := hx.2
          rw [map_smul, smul_eq_mul, mul_eq_zero] at this
          exact this.resolve_left htm
      have hWc := (hcont z₀ hz₀R).1
      have hec := (hcont z₀ hz₀R).2.1
      refine ⟨?_, ?_⟩
      · have hφ : ContinuousAt (fun z => HryniewiczCriterion.omega0 (W z) (e z) / 2) z₀ :=
          (c1x_omega0_continuous.continuousAt.comp (hWc.prodMk hec)).div_const 2
        have := c1_eq_zero_of_right _ z₀ hφ R hR fun t ht htR => by
          have h := (hsub t ht htR).1
          rw [liouville, c1x_omega0_eq] at h
          exact h
        rw [liouville, c1x_omega0_eq]
        exact this
      · have hφ : ContinuousAt (fun z => fderiv ℝ H (W z) (e z)) z₀ :=
          ((hH.1.continuous_fderiv (by simp)).continuousAt.comp hWc).clm_apply hec
        exact c1_eq_zero_of_right _ z₀ hφ R hR fun t ht htR => (hsub t ht htR).2
    -- orientation at `z₀`
    have hS₀ : W z₀ ∈ energySurface H := hWS z₀ hz₀
    have hJe : A z₀ (e z₀) = J (W z₀) (e z₀) := dz_jtilde_xi H J (u z₀) (e z₀) hexi
    obtain ⟨hJexi, -, hJpos, -⟩ := hJ.2 (W z₀) hS₀ _ _ hexi hexi
    have hpq : 0 < (starRingEnd ℂ (p z₀) * q z₀).im := by
      simp only [hpdef, hqdef]
      rw [hJe, im_conj_xiCoordC_mul H hH hS₀ hexi hJexi]
      exact hJpos he0
    obtain ⟨r, hr, hrR, hnz, hwind⟩ :=
      exists_ball_hasLoopWind_re_mul_add_im_mul (piDs H u) p q z₀ R hR m hpc hqc hpq hFpq
    refine ⟨r, hr, (ball_subset_ball hrR).trans (hRε.trans hεU), Or.inr ⟨hnz, fun hz0 => ?_⟩⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso
      have h1 := hFpq z₀ hz₀R
      rw [hm, pow_zero, Complex.one_re, Complex.one_im] at h1
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h1
      rw [h1] at hz0
      rw [hz0] at hpq
      simp at hpq
    · refine ⟨m, by exact_mod_cast hm, hz0, r / 2, half_pos hr, fun z hz hne =>
        hnz z (closedBall_subset_ball (half_lt_self hr) hz) hne, fun ρ hρ =>
          hwind ρ ⟨hρ.1, lt_trans hρ.2 (half_lt_self hr)⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U)
    (hu0 : ∀ z ∈ U, u z ≠ 0) (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ r > (0 : ℝ), ball z₀ r ⊆ U ∧
      ((∀ z ∈ ball z₀ r, piDs H u z = 0) ∨
        ((∀ z ∈ ball z₀ r, z ≠ z₀ → piDs H u z ≠ 0) ∧
          (piDs H u z₀ = 0 → ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z₀ m))) :=
  exists_ball_piDs_eq_zero_or_isolated_aux H hH J hJ U hU u hu hu0 hhol z₀ hz₀
