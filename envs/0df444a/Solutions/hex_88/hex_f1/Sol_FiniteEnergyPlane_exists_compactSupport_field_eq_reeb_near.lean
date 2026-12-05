-- Prove2me | solution 1 for FiniteEnergyPlane.exists_compactSupport_field_eq_reeb_near
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:09:03.293469+00:00
-- url     : https://prove2.me/submissions/bb5c1460-191f-49db-a1af-60e626708580

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.LocallyCompact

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
open scoped ContDiff Manifold

theorem lrf2_contDiff_grad {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  exact contDiff_pi.2 fun k => h1.clm_apply contDiff_const

theorem lrf2_contDiff_j0 {n : ℕ} {g : V n → V n} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => j0 (g y)) := by
  have : (fun y => j0 (g y)) = fun y k => lrp_sgn k * g y (lrp_sig k) :=
    funext fun y => funext fun k => lrp_j0_apply (g y) k
  rw [this]
  exact contDiff_pi.2 fun k => contDiff_const.mul ((contDiff_apply ℝ ℝ (lrp_sig k)).comp hg)

theorem lrf2_contDiff_liouville {n : ℕ} {g : V n → V n} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => liouville y (g y)) := by
  unfold liouville omega0 dot
  refine ContDiff.div_const ?_ _
  refine ContDiff.sum fun k _ => ?_
  exact ((contDiff_apply ℝ ℝ k).comp (lrf2_contDiff_j0 contDiff_id)).mul
    ((contDiff_apply ℝ ℝ k).comp hg)

theorem lrf2_liouville_smul {n : ℕ} (x v : V n) (a : ℝ) :
    liouville x (a • v) = a * liouville x v := by
  unfold liouville omega0; rw [lrp_dot_smul_right]; ring

theorem lrf2_dH_reeb {n : ℕ} (H : V n → ℝ) (y : V n) : fderiv ℝ H y (reeb H y) = 0 := by
  unfold reeb hamVF
  rw [map_smul, lrp_fderiv_eq_dot, lrp_dot_self_j0, smul_zero]

theorem lrf2_liouville_reeb {n : ℕ} (H : V n → ℝ) (y : V n) (hy : 0 < fderiv ℝ H y y) :
    liouville y (reeb H y) = 1 := by
  have hc : liouville y (hamVF H y) ≠ 0 := by
    rw [lrp_liouville_ham]; positivity
  unfold reeb
  rw [lrf2_liouville_smul, inv_mul_cancel₀ hc]

theorem exists_compactSupport_field_eq_reeb_near_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ X : V n → V n, ContDiff ℝ ∞ X ∧ (∃ K : Set (V n), IsCompact K ∧ ∀ y, y ∉ K → X y = 0) ∧
      (∀ y, fderiv ℝ H y (X y) = 0) ∧
      ∀ x ∈ energySurface H, ∀ᶠ z in 𝓝 x, X z = reeb H z ∧ liouville z (X z) = 1 := by
  have hHs : ContDiff ℝ ∞ H := hH.1
  set U : Set (V n) := {y | 0 < fderiv ℝ H y y} with hU
  have hUo : IsOpen U := by
    have : Continuous fun y => fderiv ℝ H y y :=
      (hHs.continuous_fderiv (by simp)).clm_apply continuous_id
    exact isOpen_lt continuous_const this
  have hSU : energySurface H ⊆ U := fun y hy => hH.2.2 y hy
  have hSc : IsCompact (energySurface H) := isCompact_energySurface H hH
  obtain ⟨L, hLc, hSL, hLU⟩ := exists_compact_between hSc hUo hSU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, V n)) (n := (⊤ : ℕ∞)) hSc.isClosed hSL
  have hχs : ContDiff ℝ ∞ (fun y => χ y) := contMDiff_iff_contDiff.1 χ.contMDiff
  -- smoothness of `reeb` on `U`
  have hham : ContDiff ℝ ∞ (hamVF H) := lrf2_contDiff_j0 (lrf2_contDiff_grad H hHs)
  have hc : ContDiff ℝ ∞ (fun y => liouville y (hamVF H y)) := lrf2_contDiff_liouville hham
  have hreeb : ∀ y ∈ U, ContDiffAt ℝ ∞ (reeb H) y := by
    intro y hy
    have hne : liouville y (hamVF H y) ≠ 0 := by
      rw [lrp_liouville_ham]; have : 0 < fderiv ℝ H y y := hy; positivity
    exact (hc.contDiffAt.inv hne).smul hham.contDiffAt
  refine ⟨fun y => χ y • reeb H y, ?_, ⟨L, hLc, fun y hy => by simp [hχ0 y hy]⟩, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyL : y ∈ L
    · exact hχs.contDiffAt.smul (hreeb y (hLU hyL))
    · have hev : (fun y => χ y • reeb H y) =ᶠ[𝓝 y] fun _ => (0 : V n) := by
        filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hyL] with z hz
        simp [hχ0 z hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y
    simp only [map_smul, lrf2_dH_reeb, smul_zero]
  · intro x hx
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx), hUo.mem_nhds (hSU hx)] with z hz hzU
    have hX : χ z • reeb H z = reeb H z := by rw [hz, one_smul]
    exact ⟨hX, by rw [hX]; exact lrf2_liouville_reeb H z hzU⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ X : V n → V n, ContDiff ℝ ∞ X ∧ (∃ K : Set (V n), IsCompact K ∧ ∀ y, y ∉ K → X y = 0) ∧
      (∀ y, fderiv ℝ H y (X y) = 0) ∧
      ∀ x ∈ energySurface H, ∀ᶠ z in 𝓝 x, X z = reeb H z ∧ liouville z (X z) = 1 :=
  exists_compactSupport_field_eq_reeb_near_aux H hH
