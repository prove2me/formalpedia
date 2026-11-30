-- Prove2me | solution 1 for FiniteEnergyPlane.jtilde_frame_of_mem_energySurface
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:05:07.660969+00:00
-- url     : https://prove2.me/submissions/b6e81edd-3fdf-4ec3-9756-a720869ee05b

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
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

/-! Basic identities for the normal-coordinate construction (copied from `IFL_T`, `FAS_B`). -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On `S`: `scaleToS = 1`, so `proj x = x`. -/
theorem c3n_proj_of_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : proj H x = x := by
  have hx0 : x ≠ 0 := by
    intro h0
    have := hH.2.2 x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨r, -, huniq⟩ := hH.2.1 x hx0
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨1, one_pos, by rwa [one_smul]⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos hex]
    have h2 := Classical.choose_spec hex
    rw [huniq _ h2, huniq 1 ⟨one_pos, by rwa [one_smul]⟩]
  rw [proj, h1, one_smul]

/-- The derivative of `proj` at a point of `S` is the identity on `ker dH`. -/
theorem c3n_fderiv_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (x h : V n) (hx : H x = 1)
    (hdH : fderiv ℝ H x h = 0) : fderiv ℝ (proj H) x h = h := by
  obtain ⟨-, hps, has, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hx0 : x ≠ 0 := by
    intro h0
    have := hH.2.2 x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have hU : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hUx : {y : V n | y ≠ 0} ∈ 𝓝 x := hU.mem_nhds hx0
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) x :=
    ((hps.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt
  have ha : HasFDerivAt (aCoord H) (fderiv ℝ (aCoord H) x) x :=
    ((has.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt
  have hpx : proj H x = x := c3n_proj_of_mem H hH x hx
  have hax : Real.exp (2 * aCoord H x) = 1 := by
    have h1 := (hrep x hx0).2
    rw [hpx] at h1
    have h2 : (Real.exp (2 * aCoord H x) - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 hx0
  -- derivative of `H ∘ proj`
  have hHd : HasFDerivAt H (fderiv ℝ H x) x :=
    (hH.1.differentiable (by simp) x).hasFDerivAt
  have hc1 : HasFDerivAt (fun y => H (proj H y)) ((fderiv ℝ H x).comp (fderiv ℝ (proj H) x)) x := by
    have hHd' : HasFDerivAt H (fderiv ℝ H x) (proj H x) := by rw [hpx]; exact hHd
    exact hHd'.comp x hp
  have hev1 : (fun y => H (proj H y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hUx] with y hy using (hrep y hy).1
  have hc1' : HasFDerivAt (fun y => H (proj H y)) (0 : V n →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev1
  have hz := hc1.unique hc1'
  have hdp : fderiv ℝ H x (fderiv ℝ (proj H) x h) = 0 := by
    have := congrArg (fun L : V n →L[ℝ] ℝ => L h) hz
    simpa using this
  -- derivative of `y = exp(2a) proj`
  have he : HasFDerivAt (fun y => Real.exp (2 * aCoord H y))
      (Real.exp (2 * aCoord H x) • ((2 : ℝ) • fderiv ℝ (aCoord H) x)) x :=
    (ha.const_mul 2).exp
  have hc2 := he.smul hp
  have hev2 : (fun y => Real.exp (2 * aCoord H y) • proj H y) =ᶠ[𝓝 x] id := by
    filter_upwards [hUx] with y hy using (hrep y hy).2.symm
  have hc2' : HasFDerivAt (fun y => Real.exp (2 * aCoord H y) • proj H y)
      (ContinuousLinearMap.id ℝ (V n)) x := (hasFDerivAt_id x).congr_of_eventuallyEq hev2
  have hz2 := hc2.unique hc2'
  have hval := congrArg (fun L : V n →L[ℝ] V n => L h) hz2
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hax, hpx, one_smul,
    smul_eq_mul, one_mul] at hval
  -- `h = Dproj h + (2 Da h) x`
  have happly := congrArg (fderiv ℝ H x) hval
  rw [map_add, map_smul, hdp, hdH, zero_add, smul_eq_mul] at happly
  have hD := hH.2.2 x hx
  have h2a : 2 * fderiv ℝ (aCoord H) x h = 0 := by
    rcases mul_eq_zero.1 happly with h3 | h3
    · exact h3
    · exact absurd h3 hD.ne'
  rw [h2a, zero_smul, add_zero] at hval
  exact hval


section points
variable {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1}

lemma c3n_Jt_apply (y v : V 1) :
    Jtilde H J y v =
      (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
        ((scaleToS H y)⁻¹ • reeb H (proj H y)) -
      (scaleToS H y * liouville (proj H y) v) • ((2 : ℝ) • y) +
      J (proj H y) (v -
        (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
          ((2 : ℝ) • y) -
        (scaleToS H y * liouville (proj H y) v) • ((scaleToS H y)⁻¹ • reeb H (proj H y))) := by
  simp only [Jtilde, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ka_liouvilleCLM_apply, smul_eq_mul]


lemma c3n_ne_zero_of_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

lemma c3n_scale_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    scaleToS H x = 1 :=
  ka_scale_unique H hH x (c3n_ne_zero_of_mem hH hx) 1 one_pos (by rw [one_smul]; exact hx)

lemma c3n_proj_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    proj H x = x := by
  rw [proj, c3n_scale_mem hH hx, one_smul]

lemma c3n_Jt_two_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    Jtilde H J x ((2 : ℝ) • x) = reeb H x := by
  have hD : 0 < fderiv ℝ H x x := hH.2.2 _ hx
  have hl : liouville x ((2 : ℝ) • x) = 0 := by
    unfold liouville; rw [ka_om_smul_right, ka_om_self]; simp
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, c3n_scale_mem hH hx, hl, map_smul, smul_eq_mul]
  have : (1 : ℝ) / (2 * fderiv ℝ H x x) * (2 * fderiv ℝ H x x) = 1 := by field_simp
  rw [this]; simp

lemma c3n_Jt_reeb_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    Jtilde H J x (reeb H x) = -((2 : ℝ) • x) := by
  obtain ⟨-, h1, h2, -⟩ := ka_reeb_spec H hH _ hx
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, c3n_scale_mem hH hx, h1, h2]
  simp

lemma c3n_Jt_xi_mem (hH : IsStrictlyStarShapedLevel H) {x p : V 1} (hx : x ∈ energySurface H)
    (hp : IsInXi H x p) : Jtilde H J x p = J x p := by
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, hp.1, hp.2]
  simp

lemma c3n_Jt_scale (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) : Jtilde H J (c • y) = Jtilde H J y :=
  (jtilde_isAlmostComplexOn H hH J hJ).2.2.2.2 y hy c hc

lemma c3n_Jt_contDiffAt (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (Jtilde H J) y := by
  obtain ⟨hO, hC, -⟩ := (jtilde_isAlmostComplexOn H hH J hJ).1
  exact hC.contDiffAt (hO.mem_nhds hy)

end points

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `J̃`-adapted frame at the point `ρ x` of the trivial cylinder (`x ∈ S`, `ρ > 0`). Let `u` be
tangent to `S` at `x` with nonzero contact component `pu u = u - λ₀(x)(u) R(x)`, and `k ≠ 0`. The four
vectors `(2ρ) x`, `(ρ k) R(x)`, `ρ u`, `ρ J(x)(pu u)` are linearly independent, and `J̃(ρ x)` maps
their span to itself, acting on the last two coefficients `(s, t)` as multiplication by `i`
(`(s, t) ↦ (-t, s)`) modulo the first two vectors. -/
theorem jtilde_frame_of_mem_energySurface_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (x : V 1)
    (hx : x ∈ energySurface H) (u : V 1) (hu : fderiv ℝ H x u = 0) (hpu : piXi H x u ≠ 0)
    (ρ k : ℝ) (hρ : 0 < ρ) (hk : k ≠ 0) :
    (∀ α β s t : ℝ, α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
        t • (ρ • J x (piXi H x u)) = 0 → α = 0 ∧ β = 0 ∧ s = 0 ∧ t = 0) ∧
    ∀ α β s t : ℝ, ∃ α' β' : ℝ,
      Jtilde H J (ρ • x) (α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
          t • (ρ • J x (piXi H x u))) =
        α' • ((2 * ρ) • x) + β' • ((ρ * k) • reeb H x) + (-t) • (ρ • u) +
          s • (ρ • J x (piXi H x u)) := by
  obtain ⟨-, hlR, hdR, homR⟩ := ka_reeb_spec H hH x hx
  set R := reeb H x
  set lu := liouville x u
  set pu := piXi H x u with hpudef
  have hpue : pu = u - lu • R := rfl
  have hue : u = lu • R + pu := by rw [hpue]; abel
  have hlpu : liouville x pu = 0 := by
    rw [hpue, ← ka_liouvilleCLM_apply, map_sub, map_smul, ka_liouvilleCLM_apply,
      ka_liouvilleCLM_apply, hlR, smul_eq_mul, mul_one, sub_self]
  have hdpu : fderiv ℝ H x pu = 0 := by rw [hpue, map_sub, map_smul, hdR, hu]; simp
  have hpuξ : IsInXi H x pu := ⟨hlpu, hdpu⟩
  obtain ⟨hwvξ, hJwv, hpos, -⟩ := hJ.2 x hx pu pu hpuξ hpuξ
  set wv := J x pu
  have hpos' := hpos hpu
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hx
  -- the values of `J̃(ρ x)` on the frame
  have hJs : Jtilde H J (ρ • x) = Jtilde H J x := c3n_Jt_scale hH hJ (c3n_ne_zero_of_mem hH hx) hρ
  have j1 : Jtilde H J x ((2 * ρ) • x) = ρ • R := by
    have h2 : (2 * ρ) • x = ρ • ((2 : ℝ) • x) := by rw [smul_smul, mul_comm ρ 2]
    rw [h2, map_smul, c3n_Jt_two_mem hH hx]
  have j2 : Jtilde H J x ((ρ * k) • R) = (ρ * k) • (-((2 : ℝ) • x)) := by
    rw [map_smul, c3n_Jt_reeb_mem hH hx]
  have j3 : Jtilde H J x (ρ • u) = ρ • (lu • (-((2 : ℝ) • x)) + wv) := by
    rw [map_smul, hue, map_add, map_smul, c3n_Jt_reeb_mem hH hx, c3n_Jt_xi_mem hH hx hpuξ]
  have j4 : Jtilde H J x (ρ • wv) = ρ • (-(u - lu • R)) := by
    rw [map_smul, c3n_Jt_xi_mem hH hx hwvξ, hJwv, ← hpue]
  refine ⟨?_, ?_⟩
  · intro α β s t h
    -- apply dH(x)
    have e1 := congrArg (fderiv ℝ H x) h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, hdR, hu, hwvξ.2] at e1
    have hα : α = 0 := by
      have : α * (2 * ρ * fderiv ℝ H x x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; have : 0 < 2 * ρ * fderiv ℝ H x x := by positivity
        linarith
    subst hα
    -- apply wv₀(pu, ·)
    have e3 := congrArg (fun v => omega0 pu v) h
    simp only [ka_om_add_right, ka_om_smul_right] at e3
    have o1 : omega0 pu x = 0 := by
      rw [ka_om_anti]; have : liouville x pu = omega0 x pu / 2 := rfl
      linarith
    have o2 : omega0 pu R = 0 := by rw [ka_om_anti, homR pu hdpu]; simp
    have o3 : omega0 pu u = 0 := by
      rw [hue, ka_om_add_right, ka_om_smul_right, o2, ka_om_self]; simp
    have o0 : omega0 pu 0 = 0 := by unfold omega0 dot; simp
    rw [o1, o2, o3, o0] at e3
    have ht : t = 0 := by
      have : t * (ρ * omega0 pu wv) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; have : 0 < ρ * omega0 pu wv := by positivity
        linarith
    subst ht
    -- apply wv₀(wv, ·)
    have e4 := congrArg (fun v => omega0 wv v) h
    simp only [ka_om_add_right, ka_om_smul_right] at e4
    have p1 : omega0 wv x = 0 := by
      rw [ka_om_anti]; have : liouville x wv = omega0 x wv / 2 := rfl
      linarith [hwvξ.1]
    have p2 : omega0 wv R = 0 := by rw [ka_om_anti, homR wv hwvξ.2]; simp
    have p3 : omega0 wv u = -omega0 pu wv := by
      rw [hue, ka_om_add_right, ka_om_smul_right, p2, ka_om_anti]; simp
    have p0 : omega0 wv 0 = 0 := by unfold omega0 dot; simp
    rw [p1, p2, p3, p0] at e4
    have hs : s = 0 := by
      have : s * (ρ * omega0 pu wv) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; have : 0 < ρ * omega0 pu wv := by positivity
        linarith
    subst hs
    -- remaining: β • (ρ k) R = 0
    have e2 := congrArg (liouville x) h
    have hl0 : liouville x 0 = 0 := by unfold liouville omega0 dot; simp
    rw [hl0] at e2
    simp only [zero_smul, zero_add, add_zero] at e2
    rw [← ka_liouvilleCLM_apply, map_smul, map_smul, ka_liouvilleCLM_apply, hlR] at e2
    simp only [smul_eq_mul, mul_one] at e2
    refine ⟨rfl, ?_, rfl, rfl⟩
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · exfalso; rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact hk h
  · intro α β s t
    refine ⟨-β * k - s * lu, α / k + t * lu / k, ?_⟩
    rw [hJs, map_add, map_add, map_add, map_smul (Jtilde H J x) α, map_smul (Jtilde H J x) β,
      map_smul (Jtilde H J x) s, map_smul (Jtilde H J x) t, j1, j2, j3, j4]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (x : V 1)
    (hx : x ∈ energySurface H) (u : V 1) (hu : fderiv ℝ H x u = 0) (hpu : piXi H x u ≠ 0)
    (ρ k : ℝ) (hρ : 0 < ρ) (hk : k ≠ 0) :
    (∀ α β s t : ℝ, α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
        t • (ρ • J x (piXi H x u)) = 0 → α = 0 ∧ β = 0 ∧ s = 0 ∧ t = 0) ∧
    ∀ α β s t : ℝ, ∃ α' β' : ℝ,
      Jtilde H J (ρ • x) (α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
          t • (ρ • J x (piXi H x u))) =
        α' • ((2 * ρ) • x) + β' • ((ρ * k) • reeb H x) + (-t) • (ρ • u) +
          s • (ρ • J x (piXi H x u)) :=
  jtilde_frame_of_mem_energySurface_aux H hH J hJ x hx u hu hpu ρ k hρ hk
