-- Prove2me | solution 1 for FiniteEnergyPlane.isFiniteEnergyCurve_comp_inv_exterior
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-03T09:41:51.498204+00:00
-- url     : https://prove2.me/submissions/45ddde8e-d617-498c-ad2c-118b0a00cbbc

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_ac.hex_3a.Thm_FiniteEnergyPlane_ds_dt_comp_of_hasDerivAt
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn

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

theorem pae_det_mul (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det =
      Complex.normSq c := by
  rw [ContinuousLinearMap.det]
  have : (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = ((LinearMap.mulLeft ℂ c : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) := by
    ext x <;> simp [mul_comm]
  rw [this, LinearMap.det_restrictScalars, ← Algebra.norm_complex_apply]
  congr 1
  exact LinearMap.det_mulLeft c

/-- Change of variables for `z ↦ z⁻¹` on a set avoiding `0` (inequality form). -/
theorem pae_lintegral_inv_le (s : Set ℂ) (hs : MeasurableSet s) (h0 : (0 : ℂ) ∉ s)
    (g : ℂ → ENNReal) :
    ∫⁻ z in s, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) * g z⁻¹ ≤ ∫⁻ z, g z := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt (fun y : ℂ => y⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(x ^ 2)⁻¹)).restrictScalars ℝ) s x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact ((hasDerivAt_inv hx0).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : Set.InjOn (fun y : ℂ => y⁻¹) s := fun x _ y _ h => inv_injective h
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj g
  have heq : ∀ x ∈ s, ENNReal.ofReal
      |((ContinuousLinearMap.toSpanSingleton ℂ (-(x ^ 2)⁻¹)).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| = ENNReal.ofReal ((‖x‖ ^ 4)⁻¹) := by
    intro x _
    rw [pae_det_mul, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    congr 1
    rw [norm_neg, norm_inv, norm_pow]
    ring
  calc ∫⁻ z in s, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) * g z⁻¹
      = ∫⁻ z in s, ENNReal.ofReal
          |((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * g z⁻¹ := by
        refine setLIntegral_congr_fun hs (fun x hx => ?_)
        rw [heq x hx]
    _ = ∫⁻ z in (fun y : ℂ => y⁻¹) '' s, g z := key.symm
    _ ≤ ∫⁻ z, g z := setLIntegral_le_lintegral _ _

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped Real

theorem pae_om_rot {n : ℕ} (A B : V n) (p q : ℝ) :
    omega0 (p • A + q • B) (-q • A + p • B) = (p ^ 2 + q ^ 2) * omega0 A B := by
  simp only [ka_om_add_left, ka_om_add_right, ka_om_smul_left, ka_om_smul_right, ka_om_self]
  rw [ka_om_anti B A]
  ring

theorem pae_lv_rot {n : ℕ} (x A B : V n) (α β p q : ℝ) :
    (p * α + q * β) * liouville x (-q • A + p • B) -
        (-q * α + p * β) * liouville x (p • A + q • B) =
      (p ^ 2 + q ^ 2) * (α * liouville x B - β * liouville x A) := by
  unfold liouville
  simp only [ka_om_add_right, ka_om_smul_right]
  ring

theorem pae_normSq_inv_sq (z : ℂ) : Complex.normSq (-(z ^ 2)⁻¹) = (‖z‖ ^ 4)⁻¹ := by
  rw [Complex.normSq_eq_norm_sq, norm_neg, norm_inv, norm_pow]
  ring

/-- Both densities pick up the factor `|f'(z)|²` under `z ↦ z⁻¹`. -/
theorem pae_densities_inv {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (z : ℂ) (hz : z ≠ 0)
    (ha : DifferentiableAt ℝ (fun y => aCoord H (u y)) z⁻¹)
    (hw : DifferentiableAt ℝ (fun y => proj H (u y)) z⁻¹) :
    dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ ∧
      ∀ φ : ℝ → ℝ, energyDensity H φ (fun z => u z⁻¹) z =
        (‖z‖ ^ 4)⁻¹ * energyDensity H φ u z⁻¹ := by
  have hf : HasDerivAt (fun y : ℂ => y⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
  set c : ℂ := -(z ^ 2)⁻¹
  have hN : c.re ^ 2 + c.im ^ 2 = (‖z‖ ^ 4)⁻¹ := by
    rw [← pae_normSq_inv_sq, Complex.normSq_apply]; ring
  obtain ⟨hws, hwt⟩ := ds_dt_comp_of_hasDerivAt (fun y => proj H (u y)) (fun y => y⁻¹) z c
    hf hw
  obtain ⟨has, hat⟩ := ds_dt_comp_of_hasDerivAt (fun y => aCoord H (u y)) (fun y => y⁻¹) z c
    hf ha
  refine ⟨?_, fun φ => ?_⟩
  · unfold dlambdaDensity
    rw [hws, hwt, pae_om_rot, hN]
  · unfold energyDensity
    simp only []
    rw [hws, hwt, has, hat]
    simp only [smul_eq_mul]
    rw [pae_om_rot, pae_lv_rot, hN]
    ring

theorem isFiniteEnergyCurve_comp_inv_aux2 {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) :
    IsFiniteEnergyCurve H J (ball 0 1 \ {0}) (fun z => u z⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 →
        dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ := by
  obtain ⟨hsm, hne, hhol, hE⟩ := hu
  obtain ⟨hJt, hproj, haC, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hud := contDiffOn_univ.mp hsm
  have hdiff : ∀ z : ℂ, z ≠ 0 →
      DifferentiableAt ℝ (fun y => aCoord H (u y)) z⁻¹ ∧
        DifferentiableAt ℝ (fun y => proj H (u y)) z⁻¹ := by
    intro z _
    have hy : u z⁻¹ ≠ 0 := hne _ (Set.mem_univ _)
    have hopen : ({y : V n | y ≠ 0} : Set (V n)) ∈ 𝓝 (u z⁻¹) :=
      isOpen_ne.mem_nhds hy
    refine ⟨?_, ?_⟩
    · exact ((haC.contDiffAt hopen).differentiableAt (by simp)).comp _
        (hud.differentiable (by simp) _)
    · exact ((hproj.contDiffAt hopen).differentiableAt (by simp)).comp _
        (hud.differentiable (by simp) _)
  have hdens : ∀ z : ℂ, z ≠ 0 →
      dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ ∧
        ∀ φ : ℝ → ℝ, energyDensity H φ (fun z => u z⁻¹) z =
          (‖z‖ ^ 4)⁻¹ * energyDensity H φ u z⁻¹ := fun z hz =>
    pae_densities_inv H u z hz (hdiff z hz).1 (hdiff z hz).2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun z hz => (hdens z hz).1⟩
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    exact (hud.contDiffAt.comp z ((contDiffAt_inv ℂ hz0).restrict_scalars ℝ)).contDiffWithinAt
  · intro z _
    exact hne _ (Set.mem_univ _)
  · refine isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) Set.univ _ u hhol ?_
      (fun y => y⁻¹) ?_
    · intro z _
      exact hJt.2.2 _ (hne z (Set.mem_univ _))
    · intro z hz
      exact ⟨differentiableAt_inv hz.2, Set.mem_univ _⟩
  · refine lt_of_le_of_lt ?_ hE
    unfold energy
    refine iSup₂_le fun φ hφ => ?_
    refine le_trans ?_ (le_iSup₂ (f := fun φ (_ : Admissible φ) =>
      ∫⁻ z in Set.univ, ENNReal.ofReal (energyDensity H φ u z)) φ hφ)
    rw [Measure.restrict_univ]
    have hs : MeasurableSet (ball (0 : ℂ) 1 \ {0}) :=
      measurableSet_ball.diff (measurableSet_singleton 0)
    calc ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (energyDensity H φ (fun z => u z⁻¹) z)
        = ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) *
            ENNReal.ofReal (energyDensity H φ u z⁻¹) := by
          refine setLIntegral_congr_fun hs (fun z hz => ?_)
          rw [(hdens z hz.2).2 φ, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ z, ENNReal.ofReal (energyDensity H φ u z) :=
          pae_lintegral_inv_le _ hs (fun h => h.2 rfl) _

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff Real

lemma c4d_mem {R ρ : ℝ} (hρ : 0 < ρ) (hRρ : R * ρ ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ \ {0}) : z⁻¹ ∈ {y : ℂ | R < ‖y‖} := by
  obtain ⟨hzb, hz0⟩ := hz
  have hz0' : z ≠ 0 := hz0
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0'
  have hlt : ‖z‖ < ρ := mem_ball_zero_iff.1 hzb
  show R < ‖z⁻¹‖
  rw [norm_inv, ← one_div, lt_div_iff₀ hn]
  rcases le_or_gt R 0 with hR | hR
  · nlinarith
  · nlinarith

theorem isFiniteEnergyCurve_comp_inv_exterior_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (R ρ : ℝ) (hρ : 0 < ρ) (hRρ : R * ρ ≤ 1) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J {z | R < ‖z‖} u) :
    IsFiniteEnergyCurve H J (ball 0 ρ \ {0}) (fun z => u z⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → R < ‖z⁻¹‖ →
        dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ := by
  obtain ⟨hsm, hne, hhol, hE⟩ := hu
  obtain ⟨hJt, hproj, haC, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hUo : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hca : ∀ y ∈ {z : ℂ | R < ‖z‖}, ContDiffAt ℝ ∞ u y := fun y hy =>
    (hsm y hy).contDiffAt (hUo.mem_nhds hy)
  have hdiff : ∀ z : ℂ, R < ‖z⁻¹‖ →
      DifferentiableAt ℝ (fun y => aCoord H (u y)) z⁻¹ ∧
        DifferentiableAt ℝ (fun y => proj H (u y)) z⁻¹ := by
    intro z hz
    have hy : u z⁻¹ ≠ 0 := hne _ hz
    have hopen : ({y : V n | y ≠ 0} : Set (V n)) ∈ 𝓝 (u z⁻¹) :=
      isOpen_ne.mem_nhds hy
    have hud : DifferentiableAt ℝ u z⁻¹ := (hca _ hz).differentiableAt (by simp)
    refine ⟨?_, ?_⟩
    · exact ((haC.contDiffAt hopen).differentiableAt (by simp)).comp _ hud
    · exact ((hproj.contDiffAt hopen).differentiableAt (by simp)).comp _ hud
  have hdens : ∀ z : ℂ, z ≠ 0 → R < ‖z⁻¹‖ →
      dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ ∧
        ∀ φ : ℝ → ℝ, energyDensity H φ (fun z => u z⁻¹) z =
          (‖z‖ ^ 4)⁻¹ * energyDensity H φ u z⁻¹ := fun z hz hR =>
    pae_densities_inv H u z hz (hdiff z hR).1 (hdiff z hR).2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun z hz hR => (hdens z hz hR).1⟩
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    exact ((hca _ (c4d_mem hρ hRρ hz)).comp z
      ((contDiffAt_inv ℂ hz0).restrict_scalars ℝ)).contDiffWithinAt
  · intro z hz
    exact hne _ (c4d_mem hρ hRρ hz)
  · refine isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) {z | R < ‖z‖} _ u hhol ?_
      (fun y => y⁻¹) ?_
    · intro z hz
      exact hJt.2.2 _ (hne z hz)
    · intro z hz
      exact ⟨differentiableAt_inv hz.2, c4d_mem hρ hRρ hz⟩
  · refine lt_of_le_of_lt ?_ hE
    unfold energy
    refine iSup₂_le fun φ hφ => ?_
    refine le_trans ?_ (le_iSup₂ (f := fun φ (_ : Admissible φ) =>
      ∫⁻ z in {z : ℂ | R < ‖z‖}, ENNReal.ofReal (energyDensity H φ u z)) φ hφ)
    have hs : MeasurableSet (ball (0 : ℂ) ρ \ {0}) :=
      measurableSet_ball.diff (measurableSet_singleton 0)
    calc ∫⁻ z in ball 0 ρ \ {0}, ENNReal.ofReal (energyDensity H φ (fun z => u z⁻¹) z)
        = ∫⁻ z in ball 0 ρ \ {0}, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) *
            ({z : ℂ | R < ‖z‖}.indicator
              (fun z => ENNReal.ofReal (energyDensity H φ u z))) z⁻¹ := by
          refine setLIntegral_congr_fun hs (fun z hz => ?_)
          rw [Set.indicator_of_mem (c4d_mem hρ hRρ hz), (hdens z hz.2 (c4d_mem hρ hRρ hz)).2 φ,
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ z, {z : ℂ | R < ‖z‖}.indicator
            (fun z => ENNReal.ofReal (energyDensity H φ u z)) z :=
          pae_lintegral_inv_le _ hs (fun h => h.2 rfl) _
      _ = ∫⁻ z in {z : ℂ | R < ‖z‖}, ENNReal.ofReal (energyDensity H φ u z) :=
          lintegral_indicator hUo.measurableSet _

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (R ρ : ℝ) (hρ : 0 < ρ) (hRρ : R * ρ ≤ 1) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J {z | R < ‖z‖} u) :
    IsFiniteEnergyCurve H J (ball 0 ρ \ {0}) (fun z => u z⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → R < ‖z⁻¹‖ →
        dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ :=
  isFiniteEnergyCurve_comp_inv_exterior_aux H hH J hJ R ρ hρ hRρ u hu
