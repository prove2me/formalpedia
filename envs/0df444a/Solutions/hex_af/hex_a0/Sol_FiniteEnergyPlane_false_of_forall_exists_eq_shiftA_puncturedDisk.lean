-- Prove2me | solution 1 for FiniteEnergyPlane.false_of_forall_exists_eq_shiftA_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:47:43.230241+00:00
-- url     : https://prove2.me/submissions/d58b29c3-4903-435e-976c-d4a10c690805

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_1c.hex_58.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_7d.hex_19.Thm_FiniteEnergyPlane_tendsto_aCoord_atBot_of_isNondegenerateEnd
import Theorems.hex_57.hex_a9.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.hex_73.hex_87.Thm_FiniteEnergyPlane_exists_holomorphic_eqOn_of_accPt_intersection
import Theorems.hex_b0.hex_23.Thm_FiniteEnergyPlane_eventually_dlambdaDensity_ne_zero_of_isPreconnected
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_cb.hex_d3.Thm_FiniteEnergyPlane_energyDensity_nonneg_of_isJHolomorphicOn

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

open Metric Filter Topology
open scoped ContDiff Real

/-- Away from `0`, the symplectization coordinates `aCoord H` and `proj H` are smooth. -/
theorem contDiffAt_aCoord_proj_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (aCoord H) y ∧ ContDiffAt ℝ ∞ (proj H) y := by
  have hr := (ka_scale_spec H hH y hy).1
  have hd : ContDiffAt ℝ ∞ (scaleToS H) y := ka_scale_contDiffAt H hH y hy
  constructor
  · have : aCoord H = fun y => (-1 / 2 : ℝ) * Real.log (scaleToS H y) := by
      funext y; unfold aCoord; ring
    rw [this]
    exact contDiffAt_const.mul (hd.log hr.ne')
  · have : proj H = fun y => scaleToS H y • y := rfl
    rw [this]
    exact hd.smul contDiffAt_id

theorem emb_exp_aCoord_smul_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) : Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := (ka_scale_spec H hH y hy).1
  have e : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
    unfold aCoord
    rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
      Real.exp_neg, Real.exp_log hr]
  rw [e]
  unfold proj
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- If `u : E → V n` is differentiable at `z`, `u z ≠ 0`, then the derivative of `u` at `z` is
injective if and only if the derivative at `z` of the symplectization coordinates
`w ↦ (aCoord H (u w), proj H (u w))` is. -/
theorem injective_fderiv_aCoord_proj_comp_iff_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : E → V n) (z : E)
    (hu : DifferentiableAt ℝ u z) (h0 : u z ≠ 0) :
    Function.Injective (fderiv ℝ (fun w => (aCoord H (u w), proj H (u w))) z) ↔
      Function.Injective (fderiv ℝ u z) := by
  obtain ⟨ha, hp⟩ := contDiffAt_aCoord_proj_aux H hH (u z) h0
  have hda : DifferentiableAt ℝ (aCoord H) (u z) := ha.differentiableAt (by simp)
  have hdp : DifferentiableAt ℝ (proj H) (u z) := hp.differentiableAt (by simp)
  have hA : HasFDerivAt (fun w => aCoord H (u w)) ((fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)) z :=
    hda.hasFDerivAt.comp z hu.hasFDerivAt
  have hB : HasFDerivAt (fun w => proj H (u w)) ((fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)) z :=
    hdp.hasFDerivAt.comp z hu.hasFDerivAt
  have hG := hA.prodMk hB
  rw [hG.fderiv]
  -- the formula expressing `u` through its coordinates
  have hev : (fun w => Real.exp (2 * aCoord H (u w)) • proj H (u w)) =ᶠ[𝓝 z] u := by
    filter_upwards [hu.continuousAt.eventually_ne h0] with w hw
    exact emb_exp_aCoord_smul_proj H hH (u w) hw
  have hexp := (hA.const_mul 2).exp
  have hsm := (hexp.smul hB).congr_of_eventuallyEq hev.symm
  have hdu := hsm.unique hu.hasFDerivAt
  constructor
  · intro hinj
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply (injective_iff_map_eq_zero _).1 hinj
    simp [hv]
  · intro hinj
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply (injective_iff_map_eq_zero _).1 hinj
    have hv1 : ((fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)) v = 0 := congrArg Prod.fst hv
    have hv2 : ((fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)) v = 0 := congrArg Prod.snd hv
    rw [← hdu]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.mul_apply']
    simp [hv1, hv2]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Radial scaling in the symplectization: `proj` is invariant and `a` shifts by `log c / 2`. -/
theorem ff_proj_aCoord_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) :
    proj H (c • y) = proj H y ∧ aCoord H (c • y) = aCoord H y + Real.log c / 2 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have e2 : ∃ r : ℝ, 0 < r ∧ H (r • (c • y)) = 1 :=
    ⟨r / c, div_pos hr0 hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hr1⟩
  have h1 : scaleToS H y = r := by
    unfold scaleToS
    rw [dif_pos e1]
    exact hru _ (Classical.choose_spec e1)
  have h2 : scaleToS H (c • y) = r / c := by
    unfold scaleToS
    rw [dif_pos e2]
    have hs2 := Classical.choose_spec e2
    have := hru (Classical.choose e2 * c) ⟨mul_pos hs2.1 hc, by rw [← smul_smul]; exact hs2.2⟩
    rw [← this, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨?_, ?_⟩
  · unfold proj
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']
  · unfold aCoord
    rw [h1, h2, Real.log_div hr0.ne' hc.ne']
    ring

theorem isNondegenerateEnd_shiftA_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V n) (hu : ∀ z, u z ≠ 0) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε : ℝ)
    (h : IsNondegenerateEnd H u e P ε) (c : ℝ) :
    IsNondegenerateEnd H (shiftA c u) e P ε := by
  obtain ⟨d, c', b, hb, h1, h2⟩ := h
  have hexp := Real.exp_pos (2 * c)
  have hs : ∀ z, proj H (shiftA c u z) = proj H (u z) ∧
      aCoord H (shiftA c u z) = aCoord H (u z) + c := by
    intro z
    have := ff_proj_aCoord_smul H hH _ hexp (u z) (hu z)
    refine ⟨this.1, ?_⟩
    have h3 := this.2
    rw [Real.log_exp] at h3
    simpa [shiftA, mul_div_assoc] using h3
  refine ⟨d + c, c', b, hb, ?_, ?_⟩
  · convert h1 using 2 with p
    simp only [endA, (hs _).2]
    ring
  · convert h2 using 3 with p
    simp only [endW, (hs _).1]

theorem isFastPlane_shiftA_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (c : ℝ) : IsFastPlane H J (shiftA c u) := by
  obtain ⟨hfe, ⟨P, hP, hnd⟩, hwind⟩ := hu
  have hexp := Real.exp_pos (2 * c)
  have h0 : ∀ z, u z ≠ 0 := fun z => hfe.2.1 z (Set.mem_univ z)
  refine ⟨?_, ⟨P, hP, isNondegenerateEnd_shiftA_aux H hH u h0 cylInf P 1 hnd c⟩, ?_⟩
  · have := (rescale_isFiniteEnergyCurve H hH J hJ Set.univ isOpen_univ u hfe 0 1 one_pos _ hexp).1
    have e : shiftA c u = fun w => Real.exp (2 * c) • u w := rfl
    rw [e]
    simpa using this
  · have hpi : piDs H (shiftA c u) = piDs H u := by
      have hw : (fun z => proj H (shiftA c u z)) = fun z => proj H (u z) := by
        funext z
        exact (ff_proj_aCoord_smul H hH _ hexp (u z) (h0 z)).1
      funext z
      have hw' : proj H (shiftA c u z) = proj H (u z) := congrFun hw z
      simp only [piDs, hw, hw']
    simpa only [HasWindPi, hpi] using hwind

end FiniteEnergyPlane

/-! Helpers for HWZ III Thm 1.14 (dense injective points of the projection). -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

lemma t114_isOpen_D (Γ : Finset ℂ) : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  isOpen_ball.sdiff Γ.finite_toSet.isClosed

lemma t114_isPathConnected_ball_diff (Γ : Set ℂ) (hΓ : Γ.Countable) :
    IsPathConnected (ball (0 : ℂ) 1 \ Γ) := by
  set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) with hh
  set ψ : ℂ → ℂ := fun x => (h x : ℂ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp h.continuous
  have hψinj : Function.Injective ψ := fun x y hxy => h.injective (Subtype.ext hxy)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hG := (hΓ.preimage hψinj).isPathConnected_compl_of_one_lt_rank hrank
  have himg : ψ '' (ψ ⁻¹' Γ)ᶜ = ball (0 : ℂ) 1 \ Γ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(h x).2, hx⟩
    · rintro ⟨hy, hyΓ⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ψ (h.symm ⟨y, hy⟩) ∉ Γ
        simp only [hψ, Homeomorph.apply_symm_apply]; exact hyΓ
      · simp only [hψ, Homeomorph.apply_symm_apply]
  rw [← himg]
  exact hG.image hψc

lemma t114_isPreconnected_D (Γ : Finset ℂ) : IsPreconnected (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  (t114_isPathConnected_ball_diff _ Γ.finite_toSet.countable).isConnected.isPreconnected

lemma t114_D_subset (Γ : Finset ℂ) : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ Γ :=
  Set.diff_subset_diff_left ball_subset_closedBall

lemma t114_isFEC {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {A : Set ℂ}
    {Γ : Finset ℂ} {u : ℂ → V 1} (hu : IsDiskCurve H J e z₀ A Γ u) :
    IsFiniteEnergyCurve H J (ball 0 1 \ Γ) u :=
  ⟨hu.2.1.mono (t114_D_subset Γ), fun z hz => hu.2.2.1 z (t114_D_subset Γ hz), hu.2.2.2.1,
    hu.2.2.2.2.1⟩

lemma t114_shiftA_eq (u : ℂ → V 1) (τ : ℝ) :
    shiftA τ u = fun w => Real.exp (2 * τ) • u ((0 : ℂ) + (1 : ℝ) • w) := by
  funext w; simp [shiftA]

lemma t114_isFEC_shiftA (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J U u) (τ : ℝ) :
    IsFiniteEnergyCurve H J U (shiftA τ u) := by
  have h := (rescale_isFiniteEnergyCurve H hH J hJ U hU u hu 0 1 one_pos (Real.exp (2 * τ))
    (Real.exp_pos _)).1
  have hset : {w : ℂ | (0 : ℂ) + (1 : ℝ) • w ∈ U} = U := by ext w; simp
  rw [hset] at h
  rw [t114_shiftA_eq]; exact h

lemma t114_fderiv_inj {Γ : Finset ℂ} {u : ℂ → V 1} (hemb : IsEmbeddedOnDisk Γ u) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), Function.Injective (fderiv ℝ u z) := by
  intro z hz
  have h := hemb.2 z (t114_D_subset Γ hz)
  rwa [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz.1)] at h

lemma t114_fderiv_shiftA_inj (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ u z)) (τ : ℝ) :
    ∀ z ∈ U, Function.Injective (fderiv ℝ (shiftA τ u) z) := by
  intro z hz
  have e : shiftA τ u = Real.exp (2 * τ) • u := rfl
  have hd : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [e, fderiv_const_smul hd]
  intro a b hab
  simp only [ContinuousLinearMap.smul_apply] at hab
  exact hi z hz ((smul_right_injective _ (Real.exp_pos _).ne') hab)

lemma t114_shift_rel (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1) (τ : ℝ)
    (z w : ℂ) (hw : u w ≠ 0) (h : u z = shiftA τ u w) :
    proj H (u z) = proj H (u w) ∧ aCoord H (u z) = aCoord H (u w) + τ := by
  have h' : u z = Real.exp (2 * τ) • u w := h
  obtain ⟨h1, h2⟩ := ff_proj_aCoord_smul H hH (Real.exp (2 * τ)) (Real.exp_pos _) (u w) hw
  rw [h', h1, h2, Real.log_exp]
  exact ⟨rfl, by ring⟩

lemma t114_eq_shiftA_of_proj_eq (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (z w : ℂ) (hz : u z ≠ 0) (hw : u w ≠ 0) (hp : proj H (u z) = proj H (u w)) :
    u z = shiftA (aCoord H (u z) - aCoord H (u w)) u w := by
  have ez := emb_exp_aCoord_smul_proj H hH (u z) hz
  have ew := emb_exp_aCoord_smul_proj H hH (u w) hw
  show u z = Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) • u w
  have h1 : Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) • u w =
      Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) •
        (Real.exp (2 * aCoord H (u w)) • proj H (u w)) := by rw [ew]
  rw [h1, smul_smul, ← Real.exp_add, ← hp,
    show 2 * (aCoord H (u z) - aCoord H (u w)) + 2 * aCoord H (u w) = 2 * aCoord H (u z) by
      ring, ez]

lemma t114_shiftA_ne_self (u : ℂ → V 1) (τ : ℝ) (hτ : τ ≠ 0) (z : ℂ) (hz : u z ≠ 0) :
    u z ≠ shiftA τ u z := by
  intro h
  have h' : u z = Real.exp (2 * τ) • u z := h
  have h1 : (Real.exp (2 * τ) - 1) • u z = 0 := by rw [sub_smul, one_smul, ← h', sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have : Real.exp (2 * τ) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective this
    exact hτ (by linarith)
  · exact hz h2

lemma t114_aCoord_eq_zero_of_mem (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V 1)
    (hx : H x = 1) : aCoord H x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have e := emb_exp_aCoord_smul_proj H hH x hx0
  have hp : proj H x = x := by
    have h1 : proj H x = scaleToS H x • x := rfl
    have hspec := ka_scale_spec H hH x hx0
    have h1' : scaleToS H x = 1 :=
      (hH.2.1 x hx0).unique hspec ⟨one_pos, by simpa using hx⟩
    rw [h1, h1', one_smul]
  rw [hp] at e
  have h3 : (Real.exp (2 * aCoord H x) - 1) • x = 0 := by rw [sub_smul, one_smul, e, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : Real.exp (2 * aCoord H x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective this
    linarith
  · exact absurd h4 hx0

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

lemma t114_aCoord_neg {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {ρ : ℝ}
    (he : IsEmbeddedDisk H e ρ) {z₀ : ℂ} {Γ : Finset ℂ} {u : ℂ → V 1}
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1)) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), aCoord H (u z) < 0 := by
  have hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z) atBot := by
    intro z hz
    obtain ⟨Q, -, hQ⟩ := hend z hz
    exact tendsto_aCoord_atBot_of_isNondegenerateEnd H Q u z hQ
  exact (aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ he z₀ (ball 0 ρ) subset_rfl
    Γ u hu hΓ).1

lemma t114_aCoord_continuousOn {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {A : Set ℂ} {Γ : Finset ℂ} {u : ℂ → V 1}
    (hu : IsDiskCurve H J e z₀ A Γ u) :
    ContinuousOn (fun z => aCoord H (u z)) (closedBall 0 1 \ (Γ : Set ℂ)) := by
  intro z hz
  exact ((contDiffAt_aCoord_proj H hH (u z) (hu.2.2.1 z hz)).1.continuousAt).comp_continuousWithinAt
    (hu.2.1.continuousOn z hz)

lemma t114_aCoord_sphere {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {ρ : ℝ} (he : IsEmbeddedDisk H e ρ) {z₀ : ℂ}
    {Γ : Finset ℂ} {u : ℂ → V 1} (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) :
    ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (u z) = 0 := by
  intro z hz
  obtain ⟨c, hc, -⟩ := hu.2.2.2.2.2
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hloop : ccwLoop 1 (Complex.arg z / (2 * π)) = z := by
    unfold ccwLoop
    have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
      congr 1; field_simp
    rw [this]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at h
    simpa using h
  obtain ⟨hcA, hue⟩ := hc (Complex.arg z / (2 * π))
  rw [hloop] at hue
  rw [hue]
  exact t114_aCoord_eq_zero_of_mem H hH _ (he.2.2.1 hcA)

/-- Partners of an open piece of an embedded punctured disk under a downward translation
spread to the whole punctured disk. -/
theorem forall_exists_eq_shiftA_of_isOpen_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0) (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty)
    (hWD : W ⊆ ball 0 1 \ (Γ : Set ℂ))
    (hpart : ∀ z ∈ W, ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z := by
  classical
  set D : Set ℂ := ball (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hDo : IsOpen D := t114_isOpen_D Γ
  have hDsub : D ⊆ closedBall 0 1 \ (Γ : Set ℂ) := t114_D_subset Γ
  have hfec : IsFiniteEnergyCurve H J D u := t114_isFEC hu
  have hfecs : IsFiniteEnergyCurve H J D (shiftA τ u) := t114_isFEC_shiftA H hH J hJ D hDo u hfec τ
  have hinj : ∀ z ∈ D, Function.Injective (fderiv ℝ u z) := t114_fderiv_inj hemb
  have hinjs := t114_fderiv_shiftA_inj D hDo u hfec.1 hinj τ
  have hneg := t114_aCoord_neg hH hJ he hu hend
  have hac := t114_aCoord_continuousOn hH hu
  have hsph := t114_aCoord_sphere hH he hu
  have hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), u z ≠ 0 := hu.2.2.1
  have hcu : ContinuousOn u (closedBall 0 1 \ (Γ : Set ℂ)) := hu.2.1.continuousOn
  set Dom : Set ℂ := {z | z ∈ D ∧ ∀ᶠ y in 𝓝 z, ∃ ζ ∈ D, u ζ = shiftA τ u y} with hDom
  have hDomo : IsOpen Dom := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [hDo.mem_nhds hz.1, hz.2.eventually_nhds] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hWDom : W ⊆ Dom := fun z hz => ⟨hWD hz, Filter.mem_of_superset (hW.mem_nhds hz) hpart⟩
  have hcl : closure Dom ∩ D ⊆ Dom := by
    rintro z ⟨hzc, hzD⟩
    by_cases hzDom : z ∈ Dom
    · exact hzDom
    obtain ⟨y, hyDom, hy⟩ := mem_closure_iff_seq_limit.1 hzc
    have hyz : ∀ k, y k ≠ z := fun k h => hzDom (h ▸ hyDom k)
    choose ζ hζD hζeq using fun k => (hyDom k).2.self_of_nhds
    have hζK : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1 := fun k => ball_subset_closedBall (hζD k).1
    obtain ⟨ζs, hζsK, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hζK
    have hrel : ∀ k, aCoord H (u (ζ k)) = aCoord H (u (y k)) + τ := fun k =>
      (t114_shift_rel H hH u τ _ _ (hu0 _ (hDsub (hyDom k).1)) (hζeq k)).2
    have hyφ : Tendsto (fun k => y (φ k)) atTop (𝓝 z) := hy.comp hφ.tendsto_atTop
    have hay : Tendsto (fun k => aCoord H (u (y (φ k)))) atTop (𝓝 (aCoord H (u z))) :=
      (hac z (hDsub hzD)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hyφ, Eventually.of_forall fun k => hDsub (hyDom (φ k)).1⟩)
    have haζ : Tendsto (fun k => aCoord H (u (ζ (φ k)))) atTop (𝓝 (aCoord H (u z) + τ)) := by
      have := hay.add_const τ
      exact this.congr fun k => (hrel (φ k)).symm
    have hζΓ : ζs ∉ (Γ : Set ℂ) := by
      intro hΓ
      obtain ⟨Q, -, hQ⟩ := hend ζs hΓ
      have hbot := tendsto_aCoord_atBot_of_isNondegenerateEnd H Q u ζs hQ
      have hne : ∀ k, ζ (φ k) ≠ ζs := fun k h => (hζD (φ k)).2 (h ▸ hΓ)
      have h2 : Tendsto (fun k => ζ (φ k)) atTop (𝓝[≠] ζs) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hne⟩
      exact not_tendsto_atBot_of_tendsto_nhds haζ (hbot.comp h2)
    have hζsC : ζs ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := ⟨hζsK, hζΓ⟩
    have hζlim : Tendsto (fun k => ζ (φ k)) atTop (𝓝[closedBall 0 1 \ (Γ : Set ℂ)] ζs) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hDsub (hζD (φ k))⟩
    have hζsB : ζs ∈ ball (0 : ℂ) 1 := by
      by_contra hb
      have h1 : ‖ζs‖ = 1 := by
        have := mem_closedBall_zero_iff.1 hζsK
        rw [mem_ball_zero_iff, not_lt] at hb; linarith
      have h0 : aCoord H (u ζs) = 0 := hsph ζs (by simpa using h1)
      have h3 : Tendsto (fun k => aCoord H (u (ζ (φ k)))) atTop (𝓝 (aCoord H (u ζs))) :=
        (hac ζs hζsC).tendsto.comp hζlim
      have h4 := tendsto_nhds_unique haζ h3
      have := hneg z hzD
      linarith
    have hζsD : ζs ∈ D := ⟨hζsB, hζΓ⟩
    have hushift : Tendsto (fun k => shiftA τ u (y (φ k))) atTop (𝓝 (shiftA τ u z)) := by
      have hc : ContinuousAt (shiftA τ u) z :=
        (hfecs.1.continuousOn.continuousAt (hDo.mem_nhds hzD))
      exact hc.tendsto.comp hyφ
    obtain ⟨ε, hε, ψ, -, -, -, hψD, hψeq⟩ := exists_holomorphic_eqOn_of_accPt_intersection H hH J hJ
      D D hDo hDo (shiftA τ u) u hfecs hfec hinjs hinj z ζs hzD hζsD (fun k => y (φ k))
      (fun k => ζ (φ k)) hyφ hlim (fun k h => hyz (φ k) (Prod.ext_iff.1 h).1)
      (fun k => (hζeq (φ k)).symm)
    refine ⟨hzD, Filter.mem_of_superset (ball_mem_nhds z hε) fun x hx => ⟨ψ x, hψD hx, ?_⟩⟩
    exact (hψeq hx).symm
  have hsub := (t114_isPreconnected_D Γ).subset_of_closure_inter_subset hDomo
    (by obtain ⟨w, hw⟩ := hWne; exact ⟨w, hWD hw, hWDom hw⟩) hcl
  intro z hz
  exact (hsub hz).2.self_of_nhds

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem t114_continuousOn_omega0 {n : ℕ} {s : Set ℂ} {A B : ℂ → V n} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun z => omega0 (A z) (B z)) s := by
  unfold omega0 dot
  refine continuousOn_finset_sum _ fun k _ => ?_
  refine ContinuousOn.mul ?_ ((continuous_apply k).comp_continuousOn hB)
  unfold j0
  split_ifs
  · exact ((continuous_apply _).comp_continuousOn hA).neg
  · exact (continuous_apply _).comp_continuousOn hA

/-- Partners of a convergent sequence converge (along a subsequence) to a partner of the limit. -/
lemma t114_partner_limit {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {ρ : ℝ}
    (he : IsEmbeddedDisk H e ρ) {z₀ : ℂ} {Γ : Finset ℂ} {u : ℂ → V 1}
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1)) (τ : ℝ) (hτ : τ < 0)
    (z : ℂ) (hzD : z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ)) (y ζ : ℕ → ℂ)
    (hyD : ∀ k, y k ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ)) (hy : Tendsto y atTop (𝓝 z))
    (hζD : ∀ k, ζ k ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ)) (hζeq : ∀ k, u (ζ k) = shiftA τ u (y k)) :
    ∃ ζs ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => ζ (φ k)) atTop (𝓝 ζs) ∧ u ζs = shiftA τ u z := by
  have hDsub := t114_D_subset Γ
  have hneg := t114_aCoord_neg hH hJ he hu hend
  have hac := t114_aCoord_continuousOn hH hu
  have hsph := t114_aCoord_sphere hH he hu
  have hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), u z ≠ 0 := hu.2.2.1
  have hcu : ContinuousOn u (closedBall 0 1 \ (Γ : Set ℂ)) := hu.2.1.continuousOn
  have hζK : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1 := fun k => ball_subset_closedBall (hζD k).1
  obtain ⟨ζs, hζsK, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hζK
  have hrel : ∀ k, aCoord H (u (ζ k)) = aCoord H (u (y k)) + τ := fun k =>
    (t114_shift_rel H hH u τ _ _ (hu0 _ (hDsub (hyD k))) (hζeq k)).2
  have hyφ : Tendsto (fun k => y (φ k)) atTop (𝓝 z) := hy.comp hφ.tendsto_atTop
  have hay : Tendsto (fun k => aCoord H (u (y (φ k)))) atTop (𝓝 (aCoord H (u z))) :=
    (hac z (hDsub hzD)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyφ, Eventually.of_forall fun k => hDsub (hyD (φ k))⟩)
  have haζ : Tendsto (fun k => aCoord H (u (ζ (φ k)))) atTop (𝓝 (aCoord H (u z) + τ)) :=
    (hay.add_const τ).congr fun k => (hrel (φ k)).symm
  have hζΓ : ζs ∉ (Γ : Set ℂ) := by
    intro hΓ
    obtain ⟨Q, -, hQ⟩ := hend ζs hΓ
    have hbot := tendsto_aCoord_atBot_of_isNondegenerateEnd H Q u ζs hQ
    have hne : ∀ k, ζ (φ k) ≠ ζs := fun k h => (hζD (φ k)).2 (h ▸ hΓ)
    exact not_tendsto_atBot_of_tendsto_nhds haζ
      (hbot.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hne⟩))
  have hζsC : ζs ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := ⟨hζsK, hζΓ⟩
  have hζlim : Tendsto (fun k => ζ (φ k)) atTop (𝓝[closedBall 0 1 \ (Γ : Set ℂ)] ζs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hDsub (hζD (φ k))⟩
  have hζsB : ζs ∈ ball (0 : ℂ) 1 := by
    by_contra hb
    have h1 : ‖ζs‖ = 1 := by
      have := mem_closedBall_zero_iff.1 hζsK
      rw [mem_ball_zero_iff, not_lt] at hb; linarith
    have h0 : aCoord H (u ζs) = 0 := hsph ζs (by simpa using h1)
    have h4 := tendsto_nhds_unique haζ ((hac ζs hζsC).tendsto.comp hζlim)
    have := hneg z hzD
    linarith
  refine ⟨ζs, ⟨hζsB, hζΓ⟩, φ, hφ, hlim, ?_⟩
  have hDo := t114_isOpen_D Γ
  have h1 : Tendsto (fun k => u (ζ (φ k))) atTop (𝓝 (u ζs)) := (hcu ζs hζsC).tendsto.comp hζlim
  have h2 : Tendsto (fun k => shiftA τ u (y (φ k))) atTop (𝓝 (shiftA τ u z)) := by
    have hc : ContinuousAt (shiftA τ u) z := by
      have : ContinuousAt u z :=
        (hu.2.1.continuousOn.mono hDsub).continuousAt (hDo.mem_nhds hzD)
      show ContinuousAt (fun x => Real.exp (2 * τ) • u x) z
      exact this.const_smul (Real.exp (2 * τ))
    exact hc.tendsto.comp hyφ
  exact tendsto_nhds_unique h1 (h2.congr fun k => (hζeq (φ k)).symm)

/-- An embedded punctured disk with positive `dλ`-energy is not translated downward into itself. -/
theorem false_of_forall_exists_eq_shiftA_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0)
    (hall : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ),
      u ζ = shiftA τ u z) : False := by
  classical
  set D : Set ℂ := ball (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hDo : IsOpen D := t114_isOpen_D Γ
  have hDsub : D ⊆ closedBall 0 1 \ (Γ : Set ℂ) := t114_D_subset Γ
  have hfec : IsFiniteEnergyCurve H J D u := t114_isFEC hu
  have hfecs : IsFiniteEnergyCurve H J D (shiftA τ u) := t114_isFEC_shiftA H hH J hJ D hDo u hfec τ
  have hinj : ∀ z ∈ D, Function.Injective (fderiv ℝ u z) := t114_fderiv_inj hemb
  have hinjs := t114_fderiv_shiftA_inj D hDo u hfec.1 hinj τ
  have hneg := t114_aCoord_neg hH hJ he hu hend
  have hac := t114_aCoord_continuousOn hH hu
  have hsph := t114_aCoord_sphere hH he hu
  have hu0 : ∀ z ∈ D, u z ≠ 0 := hfec.2.1
  -- the partner map
  set ψ : ℂ → ℂ := fun z => if h : z ∈ D then (hall z h).choose else z with hψ
  have hψD : ∀ z ∈ D, ψ z ∈ D := fun z hz => by
    have e : ψ z = (hall z hz).choose := by rw [hψ]; exact dif_pos hz
    rw [e]; exact (hall z hz).choose_spec.1
  have hψeq : ∀ z ∈ D, u (ψ z) = shiftA τ u z := fun z hz => by
    have e : ψ z = (hall z hz).choose := by rw [hψ]; exact dif_pos hz
    rw [e]; exact (hall z hz).choose_spec.2
  have hψinj : Set.InjOn ψ D := by
    intro x hx y hy hxy
    have h1 : shiftA τ u x = shiftA τ u y := by rw [← hψeq x hx, ← hψeq y hy, hxy]
    have h2 : u x = u y := by
      have h1' : Real.exp (2 * τ) • u x = Real.exp (2 * τ) • u y := h1
      exact smul_right_injective _ (Real.exp_pos _).ne' h1'
    exact hemb.1 (hDsub hx) (hDsub hy) h2
  have hψa : ∀ z ∈ D, aCoord H (u (ψ z)) = aCoord H (u z) + τ := fun z hz =>
    (t114_shift_rel H hH u τ _ _ (hu0 z hz) (hψeq z hz)).2
  -- `ψ` is holomorphic
  have hψhol : ∀ z ∈ D, DifferentiableAt ℂ ψ z := by
    intro z hz
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo z hz
    set y : ℕ → ℂ := fun k => z + (((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ) with hy
    have hydist : ∀ k, dist (y k) z = (r / 2) / ((k : ℝ) + 1) := by
      intro k
      have hpos : 0 < (r / 2) / ((k : ℝ) + 1) := by positivity
      rw [hy, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]
    have hyD : ∀ k, y k ∈ D := by
      intro k
      apply hrD
      rw [mem_ball, hydist]
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc (r / 2) / ((k : ℝ) + 1) ≤ r / 2 := div_le_self (by positivity) hk
        _ < r := by linarith
    have hyne : ∀ k, y k ≠ z := by
      intro k h
      have := hydist k
      rw [h, dist_self] at this
      have : (0 : ℝ) < (r / 2) / ((k : ℝ) + 1) := by positivity
      linarith
    have hylim : Tendsto y atTop (𝓝 z) := by
      have h0 : Tendsto (fun k : ℕ => (r / 2) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h1 : Tendsto (fun k : ℕ => (((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [Function.comp_def] using this
      simpa [hy] using (tendsto_const_nhds (x := z)).add h1
    obtain ⟨ζs, hζsD, φ, hφ, hlim, hζseq⟩ := t114_partner_limit hH hJ he hu hend τ hτ z hz y
      (fun k => ψ (y k)) hyD hylim (fun k => hψD _ (hyD k)) (fun k => hψeq _ (hyD k))
    obtain ⟨ε, hε, φ', hφ'd, -, -, hφ'D, hφ'eq⟩ := exists_holomorphic_eqOn_of_accPt_intersection
      H hH J hJ D D hDo hDo (shiftA τ u) u hfecs hfec hinjs hinj z ζs hz hζsD
      (fun k => y (φ k)) (fun k => ψ (y (φ k))) (hylim.comp hφ.tendsto_atTop) hlim
      (fun k h => hyne (φ k) (Prod.ext_iff.1 h).1) (fun k => (hψeq _ (hyD (φ k))).symm)
    have heq : ψ =ᶠ[𝓝 z] φ' := by
      filter_upwards [ball_mem_nhds z hε, hDo.mem_nhds hz] with x hx hxD
      apply hemb.1 (hDsub (hψD x hxD)) (hDsub (hφ'D hx))
      rw [hψeq x hxD]; exact hφ'eq hx
    exact ((hφ'd.differentiableAt (ball_mem_nhds z hε))).congr_of_eventuallyEq heq
  -- the `dλ`-energy is finite
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hfin : dlambdaEnergy H D u < ⊤ := by
    have hle : dlambdaEnergy H D u ≤ energy H D u := by
      have hed : ∀ z, energyDensity H (fun _ : ℝ => (1 : ℝ)) u z = dlambdaDensity H u z := by
        intro z; simp [energyDensity, dlambdaDensity]
      unfold energy
      refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
        ∫⁻ z in D, ENNReal.ofReal (energyDensity H φ u z)) (fun _ => (1 : ℝ)) hadm)
      unfold dlambdaEnergy
      simp only [hed]
    exact lt_of_le_of_lt hle hfec.2.2.2
  -- change of variables
  have hdiffA : ∀ z ∈ D, DifferentiableAt ℝ (fun y => aCoord H (u y)) (ψ z) := by
    intro z hz
    have hw := hψD z hz
    exact ((contDiffAt_aCoord_proj H hH (u (ψ z)) (hu0 _ hw)).1.differentiableAt (by simp)).comp _
      ((hfec.1.contDiffAt (hDo.mem_nhds hw)).differentiableAt (by simp))
  have hdiffP : ∀ z ∈ D, DifferentiableAt ℝ (fun y => proj H (u y)) (ψ z) := by
    intro z hz
    have hw := hψD z hz
    exact ((contDiffAt_aCoord_proj H hH (u (ψ z)) (hu0 _ hw)).2.differentiableAt (by simp)).comp _
      ((hfec.1.contDiffAt (hDo.mem_nhds hw)).differentiableAt (by simp))
  have hcov := (energy_comp_of_injOn H u ψ D hDo.measurableSet hψhol hψinj hdiffA hdiffP).2
  have hsame : dlambdaEnergy H D (fun z => u (ψ z)) = dlambdaEnergy H D u := by
    unfold dlambdaEnergy
    refine setLIntegral_congr_fun hDo.measurableSet fun z hz => ?_
    have hev : (fun x => proj H (u (ψ x))) =ᶠ[𝓝 z] (fun x => proj H (u x)) := by
      filter_upwards [hDo.mem_nhds hz] with x hx
      exact (t114_shift_rel H hH u τ _ _ (hu0 x hx) (hψeq x hx)).1
    simp only [dlambdaDensity, ds, dt, hev.fderiv_eq]
  have hψimg : ψ '' D ⊆ D := by rintro _ ⟨x, hx, rfl⟩; exact hψD x hx
  set O : Set ℂ := {z | z ∈ D ∧ τ < aCoord H (u z)} with hO
  have hOo : IsOpen O := by
    have := (hac.mono hDsub).isOpen_inter_preimage hDo (isOpen_Ioi (a := τ))
    convert this using 1
    ext z; simp [hO, and_comm]
  have hdisj : Disjoint (ψ '' D) O := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨-, hlt⟩
    rw [hψa x hx] at hlt
    linarith [hneg x hx]
  have hO0 : dlambdaEnergy H O u = 0 := by
    have hU := lintegral_union (f := fun z => ENNReal.ofReal (dlambdaDensity H u z))
      (μ := volume) hOo.measurableSet hdisj
    have hle : dlambdaEnergy H (ψ '' D ∪ O) u ≤ dlambdaEnergy H D u :=
      lintegral_mono_set (Set.union_subset hψimg fun x hx => hx.1)
    unfold dlambdaEnergy at hle hcov hsame
    rw [hU, ← hcov, hsame] at hle
    have hne : ∫⁻ z in D, ENNReal.ofReal (dlambdaDensity H u z) ≠ ⊤ := hfin.ne
    have hle' : (∫⁻ z in D, ENNReal.ofReal (dlambdaDensity H u z)) +
        (∫⁻ z in O, ENNReal.ofReal (dlambdaDensity H u z)) ≤
        (∫⁻ z in D, ENNReal.ofReal (dlambdaDensity H u z)) + 0 := by simpa only [add_zero] using hle
    exact le_antisymm ((ENNReal.add_le_add_iff_left hne).1 hle') zero_le
  -- a point of `O`
  have hOne : O.Nonempty := by
    have h1C : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
      refine ⟨by simp, fun h => ?_⟩
      have := hu.1 h
      simp at this
    have ha1 : aCoord H (u 1) = 0 := hsph 1 (by simp)
    obtain ⟨δ, hδ, hδa⟩ := Metric.continuousWithinAt_iff.1 (hac 1 h1C) (-τ) (by linarith)
    set S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Set.Ioo (max 0 (1 - δ)) 1 with hS
    have hSinf : S.Infinite := (Set.Ioo_infinite (max_lt (by norm_num) (by linarith))).image
      (fun a _ b _ h => Complex.ofReal_injective h)
    obtain ⟨x, ⟨t, ht, rfl⟩, hxΓ⟩ := (hSinf.diff Γ.finite_toSet).nonempty
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hxD : (t : ℂ) ∈ D := ⟨by rw [mem_ball_zero_iff, hnorm]; exact ht.2, hxΓ⟩
    have hd : dist (t : ℂ) 1 < δ := by
      rw [dist_eq_norm, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith [ht.2])]
      linarith [le_max_right 0 (1 - δ), ht.1]
    have := hδa (hDsub hxD) hd
    rw [ha1, Real.dist_eq, sub_zero] at this
    exact ⟨t, hxD, by linarith [(abs_lt.1 this).1]⟩
  obtain ⟨z, hzO⟩ := hOne
  have hA := eventually_dlambdaDensity_ne_zero_of_isPreconnected H hH J hJ D hDo
    (t114_isPreconnected_D Γ) u hfec.1 hu0 hfec.2.2.1 hpos z hzO.1
  have hOev : ∀ᶠ w in 𝓝[≠] z, w ∈ O := nhdsWithin_le_nhds (hOo.mem_nhds hzO)
  obtain ⟨y, hyO, hyd⟩ := (hOev.and hA).exists
  have hyD : y ∈ D := hyO.1
  have hypos : 0 < dlambdaDensity H u y := lt_of_le_of_ne
    (energyDensity_nonneg_of_isJHolomorphicOn H hH J hJ D u hu0 hfec.2.2.1 _ hadm hyD).2
    (Ne.symm hyd)
  -- continuity of the density
  have hpu : ContDiffOn ℝ ∞ (fun x => proj H (u x)) D := fun x hx =>
    ((contDiffAt_aCoord_proj H hH (u x) (hu0 x hx)).2.comp x
      (hfec.1.contDiffAt (hDo.mem_nhds hx))).contDiffWithinAt
  have hfd : ContinuousOn (fderiv ℝ (fun x => proj H (u x))) D :=
    hpu.continuousOn_fderiv_of_isOpen hDo (by simp)
  have hdc : ContinuousOn (dlambdaDensity H u) D := by
    have := t114_continuousOn_omega0
      (A := fun x => fderiv ℝ (fun x => proj H (u x)) x 1)
      (B := fun x => fderiv ℝ (fun x => proj H (u x)) x Complex.I)
      (hfd.clm_apply continuousOn_const) (hfd.clm_apply continuousOn_const)
    exact this
  have hev : ∀ᶠ x in 𝓝 y, x ∈ O ∧ dlambdaDensity H u y / 2 < dlambdaDensity H u x := by
    have h1 := (hdc.continuousAt (hDo.mem_nhds hyD)).eventually
      (lt_mem_nhds (show dlambdaDensity H u y / 2 < dlambdaDensity H u y by linarith))
    have hOy : ∀ᶠ x in 𝓝 y, x ∈ O := hOo.mem_nhds hyO
    exact hOy.and h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hlow : ENNReal.ofReal (dlambdaDensity H u y / 2) * volume (ball y r) ≤
      dlambdaEnergy H O u := by
    unfold dlambdaEnergy
    calc ENNReal.ofReal (dlambdaDensity H u y / 2) * volume (ball y r)
        = ∫⁻ _ in ball y r, ENNReal.ofReal (dlambdaDensity H u y / 2) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in ball y r, ENNReal.ofReal (dlambdaDensity H u x) :=
          setLIntegral_mono' measurableSet_ball fun x hx =>
            ENNReal.ofReal_le_ofReal (hball x hx).2.le
      _ ≤ ∫⁻ x in O, ENNReal.ofReal (dlambdaDensity H u x) :=
          lintegral_mono_set fun x hx => (hball x hx).1
  have hpos' : 0 < ENNReal.ofReal (dlambdaDensity H u y / 2) * volume (ball y r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' (measure_ball_pos volume y hr).ne'
  rw [hO0] at hlow
  exact absurd (lt_of_lt_of_le hpos' hlow) (lt_irrefl 0)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0)
    (hall : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ),
      u ζ = shiftA τ u z) : False :=
  false_of_forall_exists_eq_shiftA_puncturedDisk_aux H hH J hJ e ρ he z₀ Γ u hu hemb hpos hend τ hτ hall
