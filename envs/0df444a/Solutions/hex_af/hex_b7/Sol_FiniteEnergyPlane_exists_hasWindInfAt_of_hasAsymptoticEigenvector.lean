-- Prove2me | solution 1 for FiniteEnergyPlane.exists_hasWindInfAt_of_hasAsymptoticEigenvector
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-03T10:29:24.0212+00:00
-- url     : https://prove2.me/submissions/4c2990e5-93ac-43fd-b401-c6b1c8135565

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.hex_19.hex_e4.Thm_FiniteEnergyPlane_hasLoopWind_comp_add
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.hex_db.hex_c8.Thm_FiniteEnergyPlane_continuousAt_xiCoordC_prod
import Theorems.hex_7d.hex_3b.Thm_FiniteEnergyPlane_exists_xiPart_partialS_eq_of_eigenTube
import Theorems.hex_84.hex_4e.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_f3.hex_dc.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray
import Theorems.hex_44.hex_8b.Thm_FiniteEnergyPlane_isAsymptoticEigen_apply_ne_zero
import Theorems.hex_a9.hex_49.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane
open scoped ContDiff Topology in
open scoped ContDiff Topology
open scoped ContDiff Real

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

namespace FiniteEnergyPlane.WIM

open FiniteEnergyPlane

/-- `xiCoordC H x` vanishes on the radial direction `x`. -/
lemma xiCoordC_self (H : V 1 → ℝ) (x : V 1) : xiCoordC H x x = 0 := by
  have h1 : HryniewiczCriterion.omega0 x (HryniewiczCriterion.xiFrame2 H x) = 0 := by
    simp only [HryniewiczCriterion.omega0, HryniewiczCriterion.xiFrame2,
      HryniewiczCriterion.xiFrameRaw, HryniewiczCriterion.quatQ1, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    simp
    ring
  have h2 : HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) x = 0 := by
    simp only [HryniewiczCriterion.omega0, HryniewiczCriterion.xiFrame1,
      HryniewiczCriterion.xiFrameRaw, HryniewiczCriterion.quatQ2, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    simp
    ring
  rw [c1x_xiCoordC_eq, h1, h2]
  simp

lemma re_conj_mul_pos {a X : ℂ} (h : ‖X - a‖ < ‖a‖) : 0 < (starRingEnd ℂ a * X).re := by
  have h1 : starRingEnd ℂ a * X = starRingEnd ℂ a * a + starRingEnd ℂ a * (X - a) := by ring
  have h2 : (starRingEnd ℂ a * a).re = ‖a‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : |(starRingEnd ℂ a * (X - a)).re| ≤ ‖a‖ * ‖X - a‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  rw [h1, Complex.add_re, h2]
  have := neg_abs_le (starRingEnd ℂ a * (X - a)).re
  have ha : 0 ≤ ‖X - a‖ := norm_nonneg _
  nlinarith

lemma lower_of_periodic {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) (hf : Continuous f)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) (hne : ∀ t, f t ≠ 0) :
    ∃ m > 0, ∀ t, m ≤ ‖f t‖ := by
  obtain ⟨y₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMinOn
    (Set.nonempty_Icc.2 hT.le) hf.norm.continuousOn
  refine ⟨‖f y₀‖, norm_pos_iff.2 (hne y₀), fun t => ?_⟩
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico hT t 0
  rw [hyt]
  exact hmin ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma bdd_of_periodic {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) (hf : Continuous f)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) : ∃ K, 0 ≤ K ∧ ∀ t, ‖f t‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hall : ∀ t, ‖f t‖ ≤ K := by
    intro t
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico hT t 0
    rw [hyt]
    exact hK y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨K, (norm_nonneg _).trans (hall 0), hall⟩

/-- A `C¹` periodic map `ℝ → F` is Lipschitz. -/
lemma lip_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (hf : ContDiff ℝ 1 f) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) :
    ∃ C, 0 ≤ C ∧ ∀ a b, ‖f a - f b‖ ≤ C * |a - b| := by
  have hdp : Function.Periodic (deriv f) T := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g x) (funext fun y => hp y)
  obtain ⟨K, hK0, hK⟩ := bdd_of_periodic (deriv f) (hf.continuous_deriv (by simp)) hT hdp
  have hL : LipschitzWith ⟨K, hK0⟩ f :=
    lipschitzWith_of_nnnorm_deriv_le (hf.differentiable (by simp)) fun x => by
      have := hK x
      exact (show ((‖deriv f x‖₊ : ℝ)) ≤ K by simpa using this)
  refine ⟨K, hK0, fun a b => ?_⟩
  have := hL.dist_le_mul a b
  rw [dist_eq_norm, Real.dist_eq] at this
  exact this

lemma cwLoop_add_one (z₀ : ℂ) (ρ t : ℝ) : cwLoop z₀ ρ (t + 1) = cwLoop z₀ ρ t := by
  unfold cwLoop
  congr 2
  have : -((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      -((2 * π * t : ℝ) : ℂ) * Complex.I + (-1 : ℤ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cwLoop_add_sign (z₀ : ℂ) (ρ t ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    cwLoop z₀ ρ (t + ε) = cwLoop z₀ ρ t := by
  rcases hε with rfl | rfl
  · exact cwLoop_add_one z₀ ρ t
  · have := cwLoop_add_one z₀ ρ (t + -1)
    rw [neg_add_cancel_right] at this
    exact this.symm

end FiniteEnergyPlane.WIM

namespace FiniteEnergyPlane

open WIM N1

theorem exists_hasWindInfAt_of_hasAsymptoticEigenvector_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u (cylEndAt z₀) P ε μ v) :
    ∃ k : ℤ, HasXiLoopWind P v k ∧ HasWindInfAt H u (cylEndAt z₀) ε k := by
  obtain ⟨hEig, hεμ, c, τ, ρr, s₀, hτ, hρ, hrep⟩ := hv
  have hvx : IsXiLoop P v := hEig.1
  have hv0 : ∀ t, v t ≠ 0 := isAsymptoticEigen_apply_ne_zero H hH J hJ P μ v hEig
  obtain ⟨hvs, hvper, hvξ⟩ := hvx
  set W := endW H u (cylEndAt z₀) with hWdef
  have hW : ∀ s ≥ s₀, ∀ t : ℝ, W (s, t) = proj H (P.x (τ (s, t)) +
      Real.exp (ε * μ * s) • (v (τ (s, t) / P.T) + ρr (s, t))) := fun s hs t => (hrep s hs t).2
  have hT := P.T_pos
  have hxs : ContDiff ℝ ∞ P.x := ReebOrbit.contDiff_x H hH P
  -- the eigenvector loop in the global frame
  set G : ℝ → V 1 × V 1 := fun θ => (P.x (P.T * θ), v θ) with hGdef
  have hGc : Continuous G :=
    (hxs.continuous.comp (continuous_const.mul continuous_id)).prodMk hvs.continuous
  have hGp : Function.Periodic G 1 := fun θ => by
    simp only [hGdef, mul_add, mul_one, P.periodic, hvper θ]
  set f0 : ℝ → ℂ := fun θ => xiCoordC H (P.x (P.T * θ)) (v θ) with hf0def
  have hf0c : Continuous f0 := continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_xiCoordC_prod H hH (P.mem (P.T * θ))).comp (f := G) hGc.continuousAt
  have hf0p : Function.Periodic f0 1 := fun θ => by
    simp only [hf0def, mul_add, mul_one, P.periodic, hvper θ]
  have hf0ne : ∀ θ, f0 θ ≠ 0 := by
    intro θ h
    have hm := eq_xiCoordC_smul_xiFrame H hH (P.mem (P.T * θ)) (hvξ θ)
    simp only [hf0def] at h
    rw [h] at hm
    simp at hm
    exact hv0 θ hm
  obtain ⟨k, hk⟩ := exists_hasLoopWind f0 hf0c hf0p hf0ne
  refine ⟨k, hk, ?_⟩
  -- the reference loop `t ↦ -f₀(t + c/T)`
  have hneg : HasLoopWind (fun _ : ℝ => (-1 : ℂ)) 0 := by
    refine hasLoopWind_zero_of_forall_ne_ray _ continuous_const (fun _ => rfl) 1 one_ne_zero
      fun t s hs h => ?_
    have := congrArg Complex.re h
    simp at this
    linarith
  have hg : HasLoopWind (fun t => (-1 : ℂ) * f0 (t + c / P.T)) k := by
    have := hasLoopWind_mul hneg (hasLoopWind_comp_add hk (c / P.T))
    rw [zero_add] at this
    exact this
  -- constants
  obtain ⟨m, hm, hmf⟩ := lower_of_periodic f0 hf0c one_pos hf0p hf0ne
  have hK : IsCompact (Set.range G) := hGp.compact_of_continuous one_ne_zero hGc
  have huc := hK.uniformContinuousAt_of_continuousAt (fun p : V 1 × V 1 => xiCoordC H p.1 p.2)
    (fun p hp => by
      obtain ⟨θ, rfl⟩ := hp
      exact continuousAt_xiCoordC_prod H hH (P.mem (P.T * θ)))
    (Metric.dist_mem_uniformity hm)
  obtain ⟨ρ, hρ0, hρu⟩ := Metric.mem_uniformity_dist.1 huc
  obtain ⟨Cx, hCx0, hCx⟩ := lip_of_periodic P.x (hxs.of_le (by simp)) hT P.periodic
  obtain ⟨Cv, hCv0, hCv⟩ := lip_of_periodic v (hvs.of_le (by simp)) one_pos hvper
  set D := 1 + Cx + Cv / P.T with hD
  have hD1 : 1 ≤ D := by have : 0 ≤ Cv / P.T := by positivity
                         linarith
  set δ := ρ / (2 * D) with hδdef
  have hδ : 0 < δ := by positivity
  have hδD : δ * D < ρ := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hδ1 : δ + Cx * δ < ρ := by nlinarith [div_nonneg hCv0 hT.le]
  have hδ2 : Cv * δ / P.T + δ < ρ := by
    have : Cv * δ / P.T = Cv / P.T * δ := by ring
    rw [this]; nlinarith
  obtain ⟨s₁, hs₁⟩ := exists_xiPart_partialS_eq_of_eigenTube H hH P (ε * μ) ε c s₀ hεμ v
    ⟨hvs, hvper, hvξ⟩ τ ρr W hτ hρ hW δ hδ
  obtain ⟨s₂, hs₂⟩ := hτ.2 0 δ hδ
  -- smoothness of `W`
  obtain ⟨hus, hu0, -, -⟩ := hu
  set sr := -Real.log r / (2 * π) with hsr
  have hmem : ∀ p : ℝ × ℝ, sr < p.1 → cylEndAt z₀ p.1 p.2 ∈ ball z₀ r \ {z₀} := by
    intro p hp
    have hn : ‖cylEndAt z₀ p.1 p.2 - z₀‖ = Real.exp (-(2 * π * p.1)) := by
      unfold cylEndAt cwLoop
      rw [add_sub_cancel_left, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlt : Real.exp (-(2 * π * p.1)) < r := by
      rw [← Real.exp_log hr]
      refine Real.exp_lt_exp.2 ?_
      have h2 : 0 < 2 * π := by positivity
      have : -Real.log r / (2 * π) < p.1 := hp
      rw [div_lt_iff₀ h2] at this
      linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hn]; exact hlt
    · intro h
      have h0 : ‖cylEndAt z₀ p.1 p.2 - z₀‖ = 0 := by rw [Set.mem_singleton_iff.1 h, sub_self, norm_zero]
      rw [hn] at h0
      exact (Real.exp_pos _).ne' h0
  have hcyl : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylEndAt z₀ p.1 p.2) := by
    have hof : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold cylEndAt cwLoop
    fun_prop
  have hU : IsOpen (ball z₀ r \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  set O : Set (ℝ × ℝ) := {p | sr < p.1} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const continuous_fst
  have hWO : ∀ p ∈ O, ContDiffAt ℝ ∞ W p := by
    intro p hp
    have hz := hmem p hp
    have hu' : ContDiffAt ℝ ∞ u (cylEndAt z₀ p.1 p.2) := hus.contDiffAt (hU.mem_nhds hz)
    have := (proj_contDiffAt H hH (hu0 _ hz)).comp p (hu'.comp p hcyl.contDiffAt)
    exact this
  have hW1 : ∀ p ∈ O, H (W p) = 1 := fun p hp => proj_mem H hH (hu0 _ (hmem p hp))
  have hWOn : ContDiffOn ℝ ∞ W O := fun p hp => (hWO p hp).contDiffWithinAt
  have hfdO : ContinuousOn (fderiv ℝ W) O := hWOn.continuousOn_fderiv_of_isOpen hOo (by simp)
  -- periodicity of `W` in `t`
  have hWper : ∀ q : ℝ × ℝ, W (q + (0, ε)) = W q := by
    intro q
    show proj H (u (cylEndAt z₀ (q.1 + 0) (q.2 + ε))) = proj H (u (cylEndAt z₀ q.1 q.2))
    rw [add_zero]
    unfold cylEndAt
    rw [cwLoop_add_sign _ _ _ _ hε]
  have hfdper : ∀ q : ℝ × ℝ, fderiv ℝ W (q + (0, ε)) = fderiv ℝ W q := by
    intro q
    rw [← fderiv_comp_add_right]
    simp only [hWper]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨max (max s₁ s₂) (sr + 1), fun s hs => ?_⟩
  have hs1 : s₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs2 : s₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hsO : sr < s := by
    have := le_trans (le_max_right (max s₁ s₂) (sr + 1)) hs
    linarith
  have hγO : ∀ t : ℝ, ((s, ε * t) : ℝ × ℝ) ∈ O := fun t => hsO
  refine hasLoopWind_of_re_conj_mul_pos hg ?_ ?_ ?_
  · -- continuity
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hγ : Continuous (fun t : ℝ => ((s, ε * t) : ℝ × ℝ)) := by fun_prop
    have hWc : ContinuousAt (fun t => W (s, ε * t)) t :=
      (hWO _ (hγO t)).continuousAt.comp (f := fun t : ℝ => ((s, ε * t) : ℝ × ℝ)) hγ.continuousAt
    have hDc : ContinuousAt (fun t => fderiv ℝ W (s, ε * t) (1, 0)) t :=
      ((hfdO.continuousAt (hOo.mem_nhds (hγO t))).comp
        (f := fun t : ℝ => ((s, ε * t) : ℝ × ℝ)) hγ.continuousAt).clm_apply continuousAt_const
    have hR : ContinuousAt (fun t => reeb H (W (s, ε * t))) t :=
      (ka_reeb_contDiffAt H hH _ (hW1 _ (hγO t))).continuousAt.comp
        (f := fun t => W (s, ε * t)) hWc
    have hL : ContinuousAt (fun t => liouville (W (s, ε * t)) (fderiv ℝ W (s, ε * t) (1, 0))) t := by
      simp_rw [← ka_liouvilleCLM_apply]
      exact (ka_liouvilleCLM_contDiff.continuous.continuousAt.comp
        (f := fun t => W (s, ε * t)) hWc).clm_apply hDc
    have hpi : ContinuousAt (fun t => piXi H (W (s, ε * t)) (fderiv ℝ W (s, ε * t) (1, 0))) t :=
      hDc.sub (hL.smul hR)
    exact (continuousAt_xiCoordC_prod H hH (hW1 _ (hγO t))).comp
      (f := fun t => (W (s, ε * t), piXi H (W (s, ε * t)) (fderiv ℝ W (s, ε * t) (1, 0))))
      (hWc.prodMk hpi)
  · -- periodicity
    intro t
    have he : ((s, ε * (t + 1)) : ℝ × ℝ) = (s, ε * t) + (0, ε) := by
      ext <;> simp; ring
    simp only [he, ← hWdef, hWper, hfdper]
  · -- the loop stays on the side of the reference loop
    intro t
    set p : ℝ × ℝ := (s, ε * t) with hp
    obtain ⟨hWx, σ, hσ, e, he, hPr⟩ := hs₁ s hs1 (ε * t)
    simp only at hPr
    have hτb := hs₂ s hs2 (ε * t)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hτb
    set θ₀ := t + c / P.T with hθ₀
    have hTθ : P.T * θ₀ = P.T * t + c := by rw [hθ₀]; field_simp
    have hτd : |τ p - P.T * θ₀| ≤ δ := by
      have h1 : τ p - P.T * θ₀ = τ (s, ε * t) - ε * P.T * (ε * t) - c := by
        have : ε * P.T * (ε * t) = (ε * ε) * P.T * t := by ring
        rw [this, hεε, hTθ]; ring
      rw [h1]
      exact hτb
    set X := xiCoordC H (W p) (v (τ p / P.T) + e) with hX
    have hdist1 : ‖W p - P.x (P.T * θ₀)‖ < ρ := by
      calc ‖W p - P.x (P.T * θ₀)‖ ≤ ‖W p - P.x (τ p)‖ + ‖P.x (τ p) - P.x (P.T * θ₀)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ + Cx * δ := add_le_add hWx ((hCx _ _).trans (mul_le_mul_of_nonneg_left hτd hCx0))
        _ < ρ := hδ1
    have hdist2 : ‖v (τ p / P.T) + e - v θ₀‖ < ρ := by
      have h1 : |τ p / P.T - θ₀| ≤ δ / P.T := by
        have : τ p / P.T - θ₀ = (τ p - P.T * θ₀) / P.T := by field_simp
        rw [this, abs_div, abs_of_pos hT]
        exact div_le_div_of_nonneg_right hτd hT.le
      calc ‖v (τ p / P.T) + e - v θ₀‖ = ‖(v (τ p / P.T) - v θ₀) + e‖ := by congr 1; abel
        _ ≤ ‖v (τ p / P.T) - v θ₀‖ + ‖e‖ := norm_add_le _ _
        _ ≤ Cv * (δ / P.T) + δ :=
            add_le_add ((hCv _ _).trans (mul_le_mul_of_nonneg_left h1 hCv0)) he
        _ = Cv * δ / P.T + δ := by ring
        _ < ρ := hδ2
    have hXa : ‖X - f0 θ₀‖ < m := by
      have hab : dist (G θ₀) (W p, v (τ p / P.T) + e) < ρ := by
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
        exact ⟨by rw [norm_sub_rev]; exact hdist1, by rw [norm_sub_rev]; exact hdist2⟩
      have h1 := hρu hab ⟨θ₀, rfl⟩
      have h2 : dist X (f0 θ₀) < m := by rw [dist_comm]; exact h1
      rwa [dist_eq_norm] at h2
    have hpos0 : 0 < (starRingEnd ℂ (f0 θ₀) * X).re :=
      re_conj_mul_pos (lt_of_lt_of_le hXa (hmf θ₀))
    have hpi : piXi H (W p) (fderiv ℝ W p (1, 0)) =
        (σ * (ε * μ)) • (v (τ p / P.T) + e) +
          (fderiv ℝ H (W p) (fderiv ℝ W p (1, 0)) / fderiv ℝ H (W p) (W p)) • W p := by
      rw [← hPr]; simp only [piXi]; abel
    have hF : xiCoordC H (W p) (piXi H (W p) (fderiv ℝ W p (1, 0))) =
        ((σ * (ε * μ) : ℝ) : ℂ) * X := by
      rw [hpi, c1x_xiCoordC_add_smul, xiCoordC_self, mul_zero, add_zero]
    show 0 < (starRingEnd ℂ ((-1 : ℂ) * f0 θ₀) *
      xiCoordC H (W p) (piXi H (W p) (fderiv ℝ W p (1, 0)))).re
    rw [hF]
    have h3 : starRingEnd ℂ ((-1 : ℂ) * f0 θ₀) * (((σ * (ε * μ) : ℝ) : ℂ) * X) =
        ((-(σ * (ε * μ)) : ℝ) : ℂ) * (starRingEnd ℂ (f0 θ₀) * X) := by
      simp only [map_mul, map_neg, map_one]; push_cast; ring
    rw [h3, Complex.re_ofReal_mul]
    exact mul_pos (neg_pos.2 (mul_neg_of_pos_of_neg hσ hεμ)) hpos0

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u (cylEndAt z₀) P ε μ v) :
    ∃ k : ℤ, HasXiLoopWind P v k ∧ HasWindInfAt H u (cylEndAt z₀) ε k :=
  FiniteEnergyPlane.exists_hasWindInfAt_of_hasAsymptoticEigenvector_aux H hH J hJ z₀ r hr u hu P ε hε μ v hv
