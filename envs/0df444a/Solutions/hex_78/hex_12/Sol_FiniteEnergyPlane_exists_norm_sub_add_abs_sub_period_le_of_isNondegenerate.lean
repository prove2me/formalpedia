-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:43:07.761367+00:00
-- url     : https://prove2.me/submissions/4c0e9cf4-581a-4cb0-845d-916eb6327bcb

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Mathlib
import Theorems.hex_4c.hex_3a.Thm_FiniteEnergyPlane_eq_zero_of_fderiv_reebFlow_apply_eq_self
import Theorems.hex_34.hex_5b.Thm_FiniteEnergyPlane_exists_quadratic_remainder_near_compact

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

open Metric Filter Topology Set
open scoped ContDiff

set_option maxHeartbeats 1600000 in
/-- Local comparison at one point of a nondegenerate orbit. -/
theorem deepiso_local {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t)
    (hlam : ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (y : V n) (A : ℝ), H y = 1 → ‖y - P.x 0‖ ≤ ρ →
      |A - P.T| ≤ ρ → liouville (P.x 0) y = 0 →
      ‖y - P.x 0‖ + |A - P.T| ≤ C₁ * ‖Φ (-A) y - y‖ ∧
      |liouville (P.x 0) (Φ (-A) y - y) + (A - P.T)| ≤ C₁ * (‖y - P.x 0‖ + |A - P.T|) ^ 2 := by
  obtain ⟨horb, hret⟩ := eq_zero_of_fderiv_reebFlow_apply_eq_self H hH P hP Φ hΦ h0 hadd hHΦ hR
  set x₀ := P.x 0 with hx₀
  have hxS : x₀ ∈ energySurface H := P.mem 0
  have hback : Φ (-P.T) x₀ = x₀ := by
    rw [horb, hx₀, ← P.periodic, neg_add_cancel]
  set M : V n →L[ℝ] V n := fderiv ℝ (Φ (-P.T)) x₀ with hM
  set dH : V n →L[ℝ] ℝ := fderiv ℝ H x₀ with hdH
  set lam : V n →L[ℝ] ℝ := liouvilleCLM x₀ with hlamdef
  have hlamv : ∀ v, lam v = liouville x₀ v := fun v => ka_liouvilleCLM_apply x₀ v
  obtain ⟨-, hlR, hdHR, -⟩ := ka_reeb_spec H hH x₀ hxS
  have hdHpos : 0 < dH x₀ := hH.2.2 x₀ hxS
  have hMlam : ∀ v, dH v = 0 → lam (M v) = lam v := fun v hv => by
    have := hlam (-P.T) x₀ hxS v hv
    rw [hback] at this
    rw [hlamv, hlamv]; exact this
  -- the displacement map
  set Q : V n × ℝ → V n := fun z => Φ (-z.2) z.1 - z.1 with hQ
  have hQs : ContDiff ℝ ∞ Q :=
    (hΦ.comp (contDiff_snd.neg.prodMk contDiff_fst)).sub contDiff_fst
  set D := fderiv ℝ Q (x₀, P.T) with hD
  have hQD : HasFDerivAt Q D (x₀, P.T) := (hQs.differentiable (by simp) _).hasFDerivAt
  have hD1 : ∀ k, D (k, 0) = M k - k := by
    intro k
    have h1 : HasFDerivAt (fun y => Q (y, P.T)) (D.comp (ContinuousLinearMap.inl ℝ (V n) ℝ)) x₀ :=
      HasFDerivAt.comp (g := Q) (f := fun y : V n => (y, P.T)) x₀ hQD (hasFDerivAt_prodMk_left _ _)
    have hd : Differentiable ℝ (Φ (-P.T)) :=
      (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h2 : HasFDerivAt (fun y => Q (y, P.T)) (M - ContinuousLinearMap.id ℝ (V n)) x₀ :=
      (hd x₀).hasFDerivAt.sub (hasFDerivAt_id x₀)
    have h3 := congrArg (fun L : V n →L[ℝ] V n => L k) (h1.unique h2)
    simpa using h3
  have hD2 : D (0, 1) = -reeb H x₀ := by
    have h1 : HasDerivAt (fun A => Q (x₀, A)) (D (0, 1)) P.T :=
      HasFDerivAt.comp_hasDerivAt (f := fun A : ℝ => (x₀, A)) P.T hQD
        ((hasDerivAt_const P.T x₀).prodMk (hasDerivAt_id P.T))
    have h2 : HasDerivAt (fun A => Φ (-A) x₀) ((-1 : ℝ) • reeb H (Φ (-P.T) x₀)) P.T :=
      (hR (-P.T) x₀ hxS).scomp P.T (hasDerivAt_neg P.T)
    have h3 := h1.unique (h2.sub_const x₀)
    rw [h3, hback, neg_one_smul]
  have hDz : ∀ z : V n × ℝ, D z = M z.1 - z.1 - z.2 • reeb H x₀ := by
    intro z
    have e : z = (z.1, 0) + z.2 • ((0 : V n), (1:ℝ)) := by ext <;> simp
    rw [e, map_add, map_smul, hD1, hD2]; simp [sub_eq_add_neg]
  have hQ0 : Q (x₀, P.T) = 0 := by simp only [hQ, hback, sub_self]
  -- injectivity
  set Lm : (V n × ℝ) →L[ℝ] V n × ℝ × ℝ :=
    D.prod ((dH.comp (ContinuousLinearMap.fst ℝ (V n) ℝ)).prod
      (lam.comp (ContinuousLinearMap.fst ℝ (V n) ℝ))) with hLm
  have hLma : ∀ z, Lm z = (D z, dH z.1, lam z.1) := fun z => rfl
  have hker : LinearMap.ker (Lm : (V n × ℝ) →ₗ[ℝ] V n × ℝ × ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz' : (D z, dH z.1, lam z.1) = 0 := hz
    obtain ⟨z1, z23⟩ := Prod.mk_eq_zero.1 hz'
    obtain ⟨z2, z3⟩ := Prod.mk_eq_zero.1 z23
    rw [hDz] at z1
    have h1 := congrArg lam z1
    rw [map_sub, map_sub, map_smul, hMlam _ z2, map_zero, hlamv (reeb H x₀), hlR, sub_self] at h1
    have hα : z.2 = 0 := by simpa using h1
    rw [hα, zero_smul, sub_zero, sub_eq_zero] at z1
    have hk := hret z.1 ⟨by rw [← hlamv]; exact z3, z2⟩ z1
    exact Prod.ext hk hα
  obtain ⟨c, hc, hanti⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hlow : ∀ z, ‖z‖ ≤ c * ‖Lm z‖ := fun z => by
    have := hanti.le_mul_dist z 0
    simpa [dist_zero_right] using this
  -- quadratic remainders
  obtain ⟨δ₁, hδ₁, D₁, hD₁, hq₁⟩ := exists_quadratic_remainder_near_compact isOpen_univ
    (f := Q) (hQs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (isCompact_singleton (x := (x₀, P.T))) (subset_univ _)
  obtain ⟨δ₂, hδ₂, D₂, hD₂, hq₂⟩ := exists_quadratic_remainder_near_compact isOpen_univ
    (f := H) (hH.1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (isCompact_singleton (x := x₀)) (subset_univ _)
  have hq₁' := (hq₁ _ (mem_singleton _)).2.2
  have hq₂' := (hq₂ _ (mem_singleton _)).2.2
  set c₃ : ℝ := |lam (M x₀) - lam x₀| / dH x₀ with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hell : ∀ k, |lam (M k) - lam k| ≤ c₃ * |dH k| := by
    intro k
    set r := dH k / dH x₀ with hr
    have h1 : dH (k - r • x₀) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hdHpos.ne', sub_self]
    have h2 := hMlam _ h1
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    have h3 : lam (M k) - lam k = r * (lam (M x₀) - lam x₀) := by linarith
    rw [h3, abs_mul, hr, abs_div, abs_of_pos hdHpos, hc₃]
    exact le_of_eq (by ring)
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  set ρ : ℝ := min (min δ₁ δ₂) (1 / (2 * c * (D₁ + D₂ + 1))) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, 4 * c + (‖lam‖ * D₁ + c₃ * D₂), by positivity, ?_⟩
  intro y A hy hyρ hAρ hly
  set z : V n × ℝ := (y, A) - (x₀, P.T) with hz
  have hz1 : z.1 = y - x₀ := rfl
  have hz2 : z.2 = A - P.T := rfl
  have hzn : ‖z‖ = max ‖y - x₀‖ |A - P.T| := rfl
  have hzρ : ‖z‖ ≤ ρ := by rw [hzn]; exact max_le hyρ hAρ
  have hzle : ‖z‖ ≤ ‖y - x₀‖ + |A - P.T| := by
    rw [hzn]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hsum : ‖y - x₀‖ + |A - P.T| ≤ 2 * ‖z‖ := by
    rw [hzn]
    linarith [le_max_left ‖y - x₀‖ |A - P.T|, le_max_right ‖y - x₀‖ |A - P.T|]
  have hr1 : ‖Q (y, A) - D z‖ ≤ D₁ * ‖z‖ ^ 2 := by
    have := hq₁' (y, A) (by
      rw [mem_closedBall, dist_eq_norm]
      exact hzρ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [hQ0, sub_zero] at this
  have hr2 : |dH z.1| ≤ D₂ * ‖z‖ ^ 2 := by
    have h1 := hq₂' y (by
      rw [mem_closedBall, dist_eq_norm]
      exact hyρ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : H x₀ = 1 := hxS
    rw [hy, h2, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD₂)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have hr3 : lam z.1 = 0 := by
    rw [hz1, map_sub, hlamv, hlamv, hly]
    have : liouville x₀ x₀ = 0 := by unfold liouville; rw [ka_om_self, zero_div]
    rw [this, sub_zero]
  have hQe : Φ (-A) y - y = Q (y, A) := rfl
  rw [hQe]
  clear_value z
  constructor
  · have h1 := hlow z
    have h2 : ‖Lm z‖ ≤ ‖Q (y, A)‖ + (D₁ + D₂) * ‖z‖ ^ 2 := by
      have h3 : ‖D z‖ ≤ ‖Q (y, A)‖ + D₁ * ‖z‖ ^ 2 := by
        have h8 : D z = Q (y, A) - (Q (y, A) - D z) := by abel
        have h9 := norm_sub_le (Q (y, A)) (Q (y, A) - D z)
        rw [← h8] at h9
        linarith
      rw [hLma, hr3, Prod.norm_mk, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
      have h4 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      have h5 : 0 ≤ D₁ * ‖z‖ ^ 2 := by positivity
      have h6 : 0 ≤ D₂ * ‖z‖ ^ 2 := by positivity
      have h7 := norm_nonneg (Q (y, A))
      refine max_le (by linarith) (max_le (by linarith) (by linarith))
    have h3 : c * ((D₁ + D₂) * ‖z‖ ^ 2) ≤ ‖z‖ / 2 := by
      have h4 : ‖z‖ ≤ 1 / (2 * c * (D₁ + D₂ + 1)) := hzρ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      have h5 : 2 * (c * (D₁ + D₂) * ‖z‖) ≤ 1 := by
        have h6 : 0 ≤ ‖z‖ * (2 * c) := by positivity
        nlinarith
      nlinarith [norm_nonneg z]
    have h4 : ‖z‖ ≤ 2 * c * ‖Q (y, A)‖ := by
      have := mul_le_mul_of_nonneg_left h2 hc0.le
      nlinarith
    have h5 : 0 ≤ (‖lam‖ * D₁ + c₃ * D₂) * ‖Q (y, A)‖ := by positivity
    nlinarith
  · have h1 : liouville x₀ (Q (y, A)) + (A - P.T) =
        lam (Q (y, A) - D z) + (lam (M z.1) - lam z.1) := by
      have a1 : lam (Q (y, A) - D z) = lam (Q (y, A)) - lam (D z) := map_sub _ _ _
      have a2 : lam (D z) = lam (M z.1) - lam z.1 - z.2 := by
        rw [hDz, map_sub lam, map_sub lam, map_smul lam, hlamv (reeb H x₀), hlR, smul_eq_mul,
          mul_one]
      rw [a1, a2, hlamv (Q (y, A)), hz2]
      ring
    rw [h1]
    have h2 : |lam (Q (y, A) - D z)| ≤ ‖lam‖ * (D₁ * ‖z‖ ^ 2) :=
      (lam.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr1 (norm_nonneg _))
    have h3 := (hell z.1).trans (mul_le_mul_of_nonneg_left hr2 hc₃0)
    have h4 : (‖lam‖ * D₁ + c₃ * D₂) * ‖z‖ ^ 2 ≤
        (‖lam‖ * D₁ + c₃ * D₂) * (‖y - x₀‖ + |A - P.T|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzle 2) (by positivity)
    have h5 : 0 ≤ 4 * c * (‖y - x₀‖ + |A - P.T|) ^ 2 := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t)
    (hlam : ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (y : V n) (A : ℝ), H y = 1 → ‖y - P.x 0‖ ≤ ρ →
      |A - P.T| ≤ ρ → liouville (P.x 0) y = 0 →
      ‖y - P.x 0‖ + |A - P.T| ≤ C₁ * ‖Φ (-A) y - y‖ ∧
      |liouville (P.x 0) (Φ (-A) y - y) + (A - P.T)| ≤ C₁ * (‖y - P.x 0‖ + |A - P.T|) ^ 2 :=
  FiniteEnergyPlane.deepiso_local H hH P hP Φ hΦ h0 hadd hHΦ hR hlam
