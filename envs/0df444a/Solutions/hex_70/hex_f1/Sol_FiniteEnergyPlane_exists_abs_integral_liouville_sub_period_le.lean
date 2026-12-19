-- Prove2me | solution 1 for FiniteEnergyPlane.exists_abs_integral_liouville_sub_period_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:48:18.705163+00:00
-- url     : https://prove2.me/submissions/c034b3c9-27f5-4f95-a6ba-71df20af4a61

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_78.hex_12.Thm_FiniteEnergyPlane_exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_b3.hex_9d.Thm_FiniteEnergyPlane_exists_reebFlow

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

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

theorem deepiso_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) :
    liouville (a • u) w = a * liouville u w := by
  unfold liouville; rw [ka_om_smul_left]; ring

/-- The Liouville pairing is bounded and continuous. -/
theorem deepiso_bilin (n : ℕ) : ∃ om : V n →L[ℝ] V n →L[ℝ] ℝ, ∀ u v, om u v = liouville u v := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun u => (liouvilleCLM u : V n →L[ℝ] ℝ)
      map_add' := fun u v => ?_
      map_smul' := fun a u => ?_ }, fun u v => ka_liouvilleCLM_apply u v⟩
  · ext w
    simp only [ContinuousLinearMap.add_apply, ka_liouvilleCLM_apply, liouville, ka_om_add_left]
    ring
  · ext w
    simp only [ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, deepiso_om_smul_left,
      RingHom.id_apply, smul_eq_mul]

/-- Cauchy–Schwarz on `[0,1]`. -/
theorem deepiso_cs (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) ^ 2 ≤ ∫ t in (0:ℝ)..1, f t ^ 2 := by
  set m := ∫ t in (0:ℝ)..1, f t with hm
  have h2 : 0 ≤ ∫ t in (0:ℝ)..1, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h3 : (∫ t in (0:ℝ)..1, (f t - m) ^ 2) =
      (∫ t in (0:ℝ)..1, f t ^ 2) - 2 * m * m + m ^ 2 := by
    have e : (fun t => (f t - m) ^ 2) = fun t => (f t ^ 2 - 2 * m * f t) + m ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hm]
    · simp
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  nlinarith

/-- The estimate for a loop based near `x₀`. -/
theorem deepiso_loop {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x₀ : V n) (T : ℝ)
    (hT : 0 < T) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (h0 : ∀ x, Φ 0 x = x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
      fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
      ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v)
    (ρ C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hloc : ∀ (y : V n) (A : ℝ), H y = 1 → ‖y - x₀‖ ≤ ρ → |A - T| ≤ ρ → liouville x₀ y = 0 →
      ‖y - x₀‖ + |A - T| ≤ C₁ * ‖Φ (-A) y - y‖ ∧
      |liouville x₀ (Φ (-A) y - y) + (A - T)| ≤ C₁ * (‖y - x₀‖ + |A - T|) ^ 2)
    (hbd : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ x ∈ energySurface H, ‖fderiv ℝ (Φ s) x‖ ≤ C₂)
    (om : V n →L[ℝ] V n →L[ℝ] ℝ) (hom : ∀ u v, om u v = liouville u v)
    (γ γ' : ℝ → V n) (hd : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ')
    (hper : γ 1 = γ 0) (hS : ∀ t, H (γ t) = 1) (hy0 : liouville x₀ (γ 0) = 0)
    (hyρ : ‖γ 0 - x₀‖ ≤ ρ) (hl : ∀ t, |liouville (γ t) (γ' t) - T| ≤ min ρ 1) :
    |(∫ t in (0:ℝ)..1, liouville (γ t) (γ' t)) - T| ≤
      (C₁ * (C₁ * C₂) ^ 2 + ‖om‖ * (C₂ + C₁ * C₂) * C₂) *
        ∫ t in (0:ℝ)..1, ‖piXi H (γ t) (γ' t)‖ ^ 2 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hRc : Continuous fun t => reeb H (γ t) := continuous_iff_continuousAt.2 fun t =>
    (ka_reeb_contDiffAt H hH _ (hS t)).continuousAt.comp hγc.continuousAt
  set l : ℝ → ℝ := fun t => liouville (γ t) (γ' t) with hldef
  have hlc : Continuous l := by
    have : l = fun t => om (γ t) (γ' t) := by funext t; rw [hom]
    rw [this]; exact (om.continuous.comp hγc).clm_apply hc
  set f : ℝ → V n := fun t => piXi H (γ t) (γ' t) with hfdef
  have hfe : ∀ t, γ' t = l t • reeb H (γ t) + f t := fun t => by
    simp only [hfdef, hldef, piXi]; abel
  have hfc : Continuous f := hc.sub (hlc.smul hRc)
  set σ : ℝ → ℝ := fun t => ∫ τ in (0:ℝ)..t, l τ with hσ
  have hσd : ∀ t, HasDerivAt σ (l t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hlc.intervalIntegrable _ _)
      (hlc.stronglyMeasurableAtFilter _ _) hlc.continuousAt
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hσb : ∀ t ∈ Icc (0:ℝ) 1, |σ t| ≤ T + 1 := by
    intro t ht
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := l)
      (C := T + 1) (fun τ _ => by
        have h2 := (hl τ).trans (min_le_right _ _)
        rw [Real.norm_eq_abs]
        have h3 := abs_le.1 h2
        refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [hldef] at * <;> linarith [h3.1, h3.2])
    rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right (by linarith) ht.2)
  set A := σ 1 with hA
  have hAT : |A - T| ≤ min ρ 1 := by
    have h1 : A - T = ∫ t in (0:ℝ)..1, (l t - T) := by
      rw [intervalIntegral.integral_sub (hlc.intervalIntegrable _ _) intervalIntegrable_const]
      simp [hA, hσ]
    rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => l t - T) (C := min ρ 1) (fun t _ => hl t)
    simpa using this
  -- tangency
  have hdf : ∀ t, fderiv ℝ H (γ t) (f t) = 0 := by
    intro t
    have h1 : HasDerivAt (fun t => H (γ t)) (fderiv ℝ H (γ t) (γ' t)) t :=
      (hH.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t)
    have h2 : HasDerivAt (fun t => H (γ t)) 0 t := by
      rw [show (fun t => H (γ t)) = fun _ => (1:ℝ) from funext hS]; exact hasDerivAt_const _ _
    have h3 := h1.unique h2
    rw [hfe t, map_add, map_smul, (ka_reeb_spec H hH _ (hS t)).2.2.1, smul_zero, zero_add] at h3
    exact h3
  have hlf : ∀ t, liouville (γ t) (f t) = 0 := by
    intro t
    simp only [hfdef, piXi]
    rw [← hom, map_sub, map_smul, hom, hom, (ka_reeb_spec H hH _ (hS t)).2.1, smul_eq_mul,
      mul_one, sub_self]
  -- the straightened path
  set F : ℝ × V n → V n := fun p => Φ p.1 p.2 with hF
  have hFd : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    (hΦ.differentiable (by simp) p).hasFDerivAt
  have hsp : ∀ s x, fderiv ℝ (Φ s) x = (fderiv ℝ F (s, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (V n)) := fun s x =>
    (HasFDerivAt.comp (g := F) (f := fun y : V n => (s, y)) x (hFd (s, x))
      (hasFDerivAt_prodMk_right s x)).fderiv
  set β : ℝ → V n := fun t => Φ (-σ t) (γ t) with hβ
  set g : ℝ → V n := fun t => fderiv ℝ (Φ (-σ t)) (γ t) (f t) with hg
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt
  have hgc : Continuous g := by
    have h1 : Continuous fun t => fderiv ℝ F (-σ t, γ t) :=
      (hΦ.continuous_fderiv (by simp)).comp (hσc.neg.prodMk hγc)
    have h2 : g = fun t => fderiv ℝ F (-σ t, γ t) (0, f t) := by
      funext t; simp only [hg, hsp]; simp
    rw [h2]; exact h1.clm_apply (continuous_const.prodMk hfc)
  have hβd : ∀ t, HasDerivAt β (g t) t := by
    intro t
    have h1 : HasDerivAt β (fderiv ℝ F (-σ t, γ t) (-l t, γ' t)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun t => (-σ t, γ t)) t (hFd _)
        ((hσd t).neg.prodMk (hd t))
    refine h1.congr_deriv ?_
    obtain ⟨r1, r2, -⟩ := hR (-σ t) (γ t) (hS t)
    have h2' : HasDerivAt (fun s => Φ s (γ t)) (fderiv ℝ F (-σ t, γ t) (1, 0)) (-σ t) :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, γ t)) (-σ t) (hFd (-σ t, γ t))
        ((hasDerivAt_id (-σ t)).prodMk (hasDerivAt_const (-σ t) (γ t)))
    have h2 : fderiv ℝ F (-σ t, γ t) (1, 0) = reeb H (Φ (-σ t) (γ t)) := h2'.unique r1
    have h3 : ((-l t, γ' t) : ℝ × V n) = (-l t) • ((1:ℝ), (0 : V n)) + (0, γ' t) := by
      ext <;> simp
    have h4 : fderiv ℝ F (-σ t, γ t) (0, γ' t) = fderiv ℝ (Φ (-σ t)) (γ t) (γ' t) := by
      rw [hsp]; simp
    rw [h3, map_add, map_smul, h2, h4, hfe t, map_add, map_smul, r2]
    simp only [hg]
    rw [neg_smul, neg_add_cancel_left]
  have hβS : ∀ t, H (β t) = 1 := fun t => (hHΦ _ _).trans (hS t)
  have hlg : ∀ t, liouville (β t) (g t) = 0 := fun t =>
    ((hR (-σ t) (γ t) (hS t)).2.2 _ (hdf t)).trans (hlf t)
  have hgb : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ C₂ * ‖f t‖ := by
    intro t ht
    have h1 := abs_le.1 (hσb t ht)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hbd _ ⟨by linarith [h1.2], by linarith [h1.1]⟩ _ (hS t)) (norm_nonneg _))
  set e : ℝ := ∫ t in (0:ℝ)..1, ‖f t‖ with he
  have he0 : 0 ≤ e := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hβ0 : β 0 = γ 0 := by simp only [hβ, hσ0, neg_zero, h0]
  have hβ1 : β 1 = Φ (-A) (γ 0) := by simp only [hβ, hper, hA]
  have hβb : ∀ t ∈ Icc (0:ℝ) 1, ‖β t - γ 0‖ ≤ C₂ * e := by
    intro t ht
    have h1 : β t - γ 0 = ∫ τ in (0:ℝ)..t, g τ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hβd τ)
        (hgc.intervalIntegrable _ _), hβ0]
    rw [h1]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have h2 : (∫ τ in (0:ℝ)..t, ‖g τ‖) ≤ ∫ τ in (0:ℝ)..t, C₂ * ‖f τ‖ :=
      intervalIntegral.integral_mono_on ht.1 (hgc.norm.intervalIntegrable _ _)
        ((continuous_const.mul hfc.norm).intervalIntegrable _ _)
        fun τ hτ => hgb τ ⟨hτ.1, hτ.2.trans ht.2⟩
    refine h2.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfc.norm.intervalIntegrable 0 t) (hfc.norm.intervalIntegrable t 1)
    have h4 : 0 ≤ ∫ τ in t..1, ‖f τ‖ :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ => norm_nonneg _
    rw [he]; linarith
  obtain ⟨b1, b2⟩ := hloc (γ 0) A (hS 0) hyρ (hAT.trans (min_le_left _ _)) hy0
  rw [← hβ1] at b1 b2
  have hN : ‖γ 0 - x₀‖ + |A - T| ≤ C₁ * C₂ * e := by
    refine b1.trans ?_
    have := mul_le_mul_of_nonneg_left (hβb 1 ⟨zero_le_one, le_rfl⟩) hC₁
    linarith
  have hlβ : |liouville x₀ (β 1 - γ 0)| ≤ ‖om‖ * (C₂ + C₁ * C₂) * C₂ * e ^ 2 := by
    have h1 : liouville x₀ (β 1 - γ 0) = ∫ t in (0:ℝ)..1, om (x₀ - β t) (g t) := by
      have h2 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => om x₀ (β t)) (om (x₀ - β t) (g t)) t := by
        intro t _
        refine ((om x₀).hasFDerivAt.comp_hasDerivAt t (hβd t)).congr_deriv ?_
        rw [map_sub, ContinuousLinearMap.sub_apply, hom (β t), hlg, sub_zero]
      have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβd t).continuousAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
        (((om.continuous.comp (continuous_const.sub hβc)).clm_apply hgc).intervalIntegrable _ _),
        hβ0, ← map_sub, hom]
    rw [h1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβd t).continuousAt
    have h3 : (∫ t in (0:ℝ)..1, ‖om (x₀ - β t) (g t)‖) ≤
        ∫ t in (0:ℝ)..1, ‖om‖ * ((C₂ + C₁ * C₂) * e) * C₂ * ‖f t‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((om.continuous.comp (continuous_const.sub hβc)).clm_apply hgc).norm.intervalIntegrable
          _ _) ((continuous_const.mul hfc.norm).intervalIntegrable _ _) fun t ht => ?_
      have h4 : ‖x₀ - β t‖ ≤ (C₂ + C₁ * C₂) * e := by
        have h5 := norm_sub_le_norm_sub_add_norm_sub x₀ (γ 0) (β t)
        have h6 := hβb t ht
        rw [norm_sub_rev] at h6
        rw [norm_sub_rev x₀ (γ 0)] at h5
        have h7 := abs_nonneg (A - T)
        linarith
      refine (om.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc (‖om‖ * ((C₂ + C₁ * C₂) * e))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (norm_nonneg om)) (hgb t ht) (norm_nonneg _)
        (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, ← he]; ring
  have he2 : e ^ 2 ≤ ∫ t in (0:ℝ)..1, ‖f t‖ ^ 2 := deepiso_cs _ hfc.norm
  have hfin : |A - T| ≤ (C₁ * (C₁ * C₂) ^ 2 + ‖om‖ * (C₂ + C₁ * C₂) * C₂) * e ^ 2 := by
    have h1 : |A - T| ≤ |liouville x₀ (β 1 - γ 0) + (A - T)| + |liouville x₀ (β 1 - γ 0)| := by
      have := abs_sub (liouville x₀ (β 1 - γ 0) + (A - T)) (liouville x₀ (β 1 - γ 0))
      rwa [add_sub_cancel_left] at this
    have h2 : (‖γ 0 - x₀‖ + |A - T|) ^ 2 ≤ (C₁ * C₂ * e) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN 2
    have h3 := mul_le_mul_of_nonneg_left h2 hC₁
    calc |A - T| ≤ C₁ * (C₁ * C₂ * e) ^ 2 + ‖om‖ * (C₂ + C₁ * C₂) * C₂ * e ^ 2 := by linarith
      _ = _ := by ring
  exact hfin.trans (mul_le_mul_of_nonneg_left he2 (by positivity))

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- A function with value `0` and derivative `1` at `0` changes sign at arbitrarily small scale. -/
theorem deepiso_sign (g : ℝ → ℝ) (h0 : g 0 = 0) (hd : HasDerivAt g 1 0) (p : ℝ → Prop)
    (hp : ∀ᶠ τ in 𝓝 (0:ℝ), p τ) :
    ∃ r > 0, 0 < g r ∧ g (-r) < 0 ∧ ∀ τ, |τ| ≤ r → p τ := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hd).def (show (0:ℝ) < 1 / 2 by norm_num)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and hp)
  have hlt : ∀ τ : ℝ, |τ| ≤ ε / 2 → dist τ 0 < ε := fun τ h => by
    rw [Real.dist_eq, sub_zero]; linarith
  have hh : |ε / 2| = ε / 2 := abs_of_pos (by positivity)
  refine ⟨ε / 2, by positivity, ?_, ?_, fun τ h => (hb (hlt τ h)).2⟩
  · have h2 := (hb (hlt (ε / 2) hh.le)).1
    simp only [h0, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, hh] at h2
    have := (abs_le.1 h2).1
    linarith
  · have h2 := (hb (hlt (-(ε / 2)) (by rw [abs_neg, hh]))).1
    simp only [h0, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_neg, hh] at h2
    have := (abs_le.1 h2).2
    linarith

set_option maxHeartbeats 800000 in
theorem exists_abs_integral_liouville_sub_period_le_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (γ γ' : ℝ → V n) (c : ℝ),
      (∀ t, HasDerivAt γ (γ' t) t) → Continuous γ' → Function.Periodic γ 1 →
      (∀ t, H (γ t) = 1) →
      (∀ t, ‖γ t - P.x (P.T * t + c)‖ ≤ θ ∧
        ‖γ' t - P.T • reeb H (P.x (P.T * t + c))‖ ≤ θ) →
      |(∫ t in (0:ℝ)..1, liouville (γ t) (γ' t)) - P.T| ≤
        C * ∫ t in (0:ℝ)..1, ‖piXi H (γ t) (γ' t)‖ ^ 2 := by
  obtain ⟨Φ, hΦ, h0, hadd, -, hHΦ, hR⟩ := exists_reebFlow H hH
  obtain ⟨ρ, hρ, C₁, hC₁, hloc⟩ := exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate H hH P hP Φ hΦ h0 hadd hHΦ
    (fun t x hx => (hR t x hx).1) (fun t x hx => (hR t x hx).2.2)
  have hT := P.T_pos
  have hScpt := isCompact_energySurface H hH
  obtain ⟨om, hom⟩ := deepiso_bilin n
  -- uniform constants on the level
  obtain ⟨C₂', hC₂'⟩ := (isCompact_Icc (a := -(P.T + 1)) (b := P.T + 1)).prod hScpt
    |>.exists_bound_of_continuousOn (f := fun p : ℝ × V n => fderiv ℝ (Φ p.1) p.2) (by
      have e : (fun p : ℝ × V n => fderiv ℝ (Φ p.1) p.2) = fun p =>
          (fderiv ℝ (fun p : ℝ × V n => Φ p.1 p.2) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (V n)) := by
        funext p
        exact (HasFDerivAt.comp (g := fun p : ℝ × V n => Φ p.1 p.2) (f := fun y : V n => (p.1, y))
          p.2 (hΦ.differentiable (by simp) (p.1, p.2)).hasFDerivAt
          (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
      rw [e]
      exact ((hΦ.continuous_fderiv (by simp)).clm_comp continuous_const).continuousOn)
  obtain ⟨Sb, hSb⟩ := hScpt.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  obtain ⟨Rb, hRb⟩ := hScpt.exists_bound_of_continuousOn (f := reeb H)
    (fun x hx => (ka_reeb_contDiffAt H hH x hx).continuousAt.continuousWithinAt)
  set x₀ := P.x 0 with hx₀
  have hSb0 : 0 ≤ Sb := (norm_nonneg _).trans (hSb x₀ (P.mem 0))
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hRb x₀ (P.mem 0))
  set C₂ := max C₂' 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  -- the sign-changing scale
  have hxc : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  have hg0 : om x₀ (P.x 0) = 0 := by
    rw [hom, ← hx₀]; unfold liouville; rw [ka_om_self, zero_div]
  have hgd : HasDerivAt (fun τ => om x₀ (P.x τ)) 1 0 := by
    refine ((om x₀).hasFDerivAt.comp_hasDerivAt 0 (P.hasDerivAt 0)).congr_deriv ?_
    rw [hom]; exact (ka_reeb_spec H hH _ (P.mem 0)).2.1
  obtain ⟨r, hr, hrp, hrn, hrc⟩ := deepiso_sign (fun τ => om x₀ (P.x τ)) hg0 hgd
    (fun τ => ‖P.x τ - x₀‖ < ρ / 2) (by
      have h1 : Continuous fun τ => ‖P.x τ - x₀‖ := (hxc.sub continuous_const).norm
      have h2 := h1.tendsto 0
      simp only [← hx₀, sub_self, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds (by positivity)))
  set a := min (om x₀ (P.x r)) (-om x₀ (P.x (-r))) with ha
  have ha0 : 0 < a := lt_min hrp (neg_pos.2 hrn)
  set K₀ := ‖om‖ * (P.T * Rb + 1) + ‖om‖ * Sb + 1 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  have hb0 : 0 < ‖om‖ * ‖x₀‖ + 1 := by positivity
  set θ := min (min (ρ / 2) 1) (min (a / (2 * (‖om‖ * ‖x₀‖ + 1))) (min ρ 1 / K₀)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ * (2 * (‖om‖ * ‖x₀‖ + 1)) ≤ a :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hθ4 : θ * K₀ ≤ min ρ 1 :=
    (le_div_iff₀ hK₀0).1 ((min_le_right _ _).trans (min_le_right _ _))
  set C := C₁ * (C₁ * C₂) ^ 2 + ‖om‖ * (C₂ + C₁ * C₂) * C₂ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨θ, hθ0, C + 1, by positivity, ?_⟩
  intro γ γ' c hd hc hper hS hclose
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  -- the action density is close to `T`
  have hl : ∀ t, |liouville (γ t) (γ' t) - P.T| ≤ min ρ 1 := by
    intro t
    obtain ⟨c1, c2⟩ := hclose t
    set X := P.x (P.T * t + c) with hX
    have hXS : X ∈ energySurface H := P.mem _
    have e1 : liouville (γ t) (γ' t) - P.T =
        om (γ t - X) (γ' t) + om X (γ' t - P.T • reeb H X) := by
      rw [map_sub, ContinuousLinearMap.sub_apply, map_sub (om X), map_smul, hom X (reeb H X),
        (ka_reeb_spec H hH X hXS).2.1, hom (γ t), smul_eq_mul]
      ring
    have e2 : ‖γ' t‖ ≤ P.T * Rb + 1 := by
      have h1 := norm_le_norm_add_norm_sub' (γ' t) (P.T • reeb H X)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT] at h1
      have h2 := mul_le_mul_of_nonneg_left (hRb X hXS) hT.le
      linarith
    rw [e1]
    refine (abs_add_le _ _).trans (le_trans ?_ hθ4)
    have h1 : |om (γ t - X) (γ' t)| ≤ ‖om‖ * θ * (P.T * Rb + 1) :=
      (om.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left c1 (norm_nonneg om)) e2
        (norm_nonneg _) (by positivity))
    have h2 : |om X (γ' t - P.T • reeb H X)| ≤ ‖om‖ * Sb * θ :=
      (om.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hSb X hXS)
        (norm_nonneg om)) c2 (norm_nonneg _) (by positivity))
    rw [hK₀]; nlinarith
  -- choose the base point
  have hφc : Continuous fun t => om x₀ (γ t) := (om x₀).continuous.comp hγc
  have hdiff : ∀ t, |om x₀ (γ t) - om x₀ (P.x (P.T * t + c))| < a := by
    intro t
    rw [← map_sub]
    have h1 := (om.le_opNorm₂ x₀ (γ t - P.x (P.T * t + c))).trans
      (mul_le_mul_of_nonneg_left (hclose t).1 (by positivity))
    rw [Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ‖om‖ * ‖x₀‖ * θ := by positivity
    nlinarith
  have hle : (-r - c) / P.T ≤ (r - c) / P.T := by
    gcongr; linarith
  obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc hle hφc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from by
      constructor
      · have h1 := (abs_lt.1 (hdiff ((-r - c) / P.T))).2
        rw [show P.T * ((-r - c) / P.T) + c = -r by field_simp; ring] at h1
        have h2 : a ≤ -om x₀ (P.x (-r)) := min_le_right _ _
        linarith
      · have h1 := (abs_lt.1 (hdiff ((r - c) / P.T))).1
        rw [show P.T * ((r - c) / P.T) + c = r by field_simp; ring] at h1
        have h2 : a ≤ om x₀ (P.x r) := min_le_left _ _
        linarith)
  have hτ : |P.T * t₀ + c| ≤ r := by
    have h1 := (div_le_iff₀ hT).1 ht₀.1
    have h2 := (le_div_iff₀ hT).1 ht₀.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbase : ‖γ t₀ - x₀‖ ≤ ρ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (γ t₀) (P.x (P.T * t₀ + c)) x₀
    linarith [(hclose t₀).1, hrc _ hτ]
  -- apply the estimate to the shifted loop
  have hper' : Function.Periodic γ' 1 := by
    intro t
    have h1 : HasDerivAt (fun t => γ (t + 1)) (γ' (t + 1)) t := (hd (t + 1)).comp_add_const t 1
    rw [show (fun t => γ (t + 1)) = γ from funext hper] at h1
    exact h1.unique (hd t)
  have key := deepiso_loop H hH x₀ P.T hT Φ hΦ h0 hHΦ hR ρ C₁ C₂ hC₁ hC₂0 hloc
    (fun s hs x hx => (hC₂' (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)) om hom
    (fun t => γ (t + t₀)) (fun t => γ' (t + t₀)) (fun t => (hd (t + t₀)).comp_add_const t t₀)
    (hc.comp (continuous_id.add continuous_const))
    (by simp only [zero_add]; rw [add_comm]; exact hper t₀) (fun t => hS _)
    (by simp only [zero_add]; rw [← hom]; exact hzero) (by simpa using hbase) (fun t => hl _)
  have hshift : ∀ f : ℝ → ℝ, Function.Periodic f 1 →
      ∫ t in (0:ℝ)..1, f (t + t₀) = ∫ t in (0:ℝ)..1, f t := by
    intro f hf
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ) t₀]
    have := hf.intervalIntegral_add_eq t₀ 0
    simpa using this
  rw [hshift (fun t => liouville (γ t) (γ' t)) (fun t => by simp only [hper t, hper' t]),
    hshift (fun t => ‖piXi H (γ t) (γ' t)‖ ^ 2) (fun t => by simp only [hper t, hper' t])] at key
  refine key.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (γ γ' : ℝ → V n) (c : ℝ),
      (∀ t, HasDerivAt γ (γ' t) t) → Continuous γ' → Function.Periodic γ 1 →
      (∀ t, H (γ t) = 1) →
      (∀ t, ‖γ t - P.x (P.T * t + c)‖ ≤ θ ∧
        ‖γ' t - P.T • reeb H (P.x (P.T * t + c))‖ ≤ θ) →
      |(∫ t in (0:ℝ)..1, liouville (γ t) (γ' t)) - P.T| ≤
        C * ∫ t in (0:ℝ)..1, ‖piXi H (γ t) (γ' t)‖ ^ 2 :=
  FiniteEnergyPlane.exists_abs_integral_liouville_sub_period_le_aux H hH P hP
