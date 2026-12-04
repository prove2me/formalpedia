-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:04:30.088542+00:00
-- url     : https://prove2.me/submissions/96aaf9b4-2b95-4998-aa14-d96ac62e3f85

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib

open Metric Filter Topology
open scoped ContDiff
open FiniteEnergyPlane

/-! Basic identities for the Liouville form and the Reeb field (copied, renamed, from the `lrt_*` helpers of
accepted solution a386257a). -/


set_option linter.unusedSimpArgs false

def lrt_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def lrt_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem lrt_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((lrt_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold lrt_sig; split_ifs <;> rfl

theorem lrt_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrt_sig (lrt_sig k) = k := by
  ext
  rw [lrt_sig_val, lrt_sig_val]
  split_ifs <;> omega

theorem lrt_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrt_sgn (lrt_sig k) = - lrt_sgn k := by
  unfold lrt_sgn
  rw [lrt_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem lrt_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : lrt_sgn k * lrt_sgn k = 1 := by
  unfold lrt_sgn; split_ifs <;> norm_num

def lrt_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm lrt_sig lrt_sig_sig

theorem lrt_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : lrt_sigE n k = lrt_sig k := rfl

theorem lrt_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = lrt_sgn k * v (lrt_sig k) := by
  unfold j0 lrt_sgn lrt_sig
  split_ifs <;> simp

theorem lrt_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [lrt_j0_apply, lrt_j0_apply, lrt_sig_sig, lrt_sgn_sig]
  simp only [Pi.neg_apply]
  have := lrt_sgn_sq k
  linear_combination (-(v k)) * this

theorem lrt_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [lrt_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem lrt_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [lrt_j0_apply, Pi.add_apply]; ring

theorem lrt_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [lrt_j0_apply, Pi.sub_apply]; ring

theorem lrt_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrt_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrt_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [lrt_dot_comm, lrt_dot_smul_right, lrt_dot_comm]

theorem lrt_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrt_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [lrt_dot_comm, lrt_dot_add_right, lrt_dot_comm, lrt_dot_comm u]

theorem lrt_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrt_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [lrt_dot_comm, lrt_dot_sub_right, lrt_dot_comm, lrt_dot_comm u]

theorem lrt_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem lrt_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [lrt_dot_comm, lrt_dot_neg_right, lrt_dot_comm]

theorem lrt_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (lrt_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [lrt_sigE_apply, lrt_j0_apply, lrt_sig_sig, lrt_sgn_sig]
  ring

theorem lrt_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [lrt_dot_j0_left, lrt_j0_j0, lrt_dot_neg_right, neg_neg]

theorem lrt_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := lrt_dot_j0_left u u
  rw [lrt_dot_comm] at this
  linarith

theorem lrt_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem lrt_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [lrt_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrt_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [lrt_dot_j0_j0, lrt_fderiv_eq_dot, lrt_dot_comm]

theorem lrt_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [lrt_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [lrt_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, lrt_fderiv_eq_dot, lrt_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [lrt_j0_smul, lrt_j0_j0, lrt_dot_smul_left, lrt_dot_neg_left,
      ← lrt_fderiv_eq_dot, hw]; ring

theorem lrt_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [lrt_j0_add, lrt_dot_add_left]
theorem lrt_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [lrt_dot_add_right]
theorem lrt_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [lrt_j0_sub, lrt_dot_sub_left]
theorem lrt_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [lrt_dot_sub_right]
theorem lrt_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [lrt_j0_smul, lrt_dot_smul_left]
theorem lrt_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [lrt_dot_smul_right]
theorem lrt_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [lrt_dot_j0_left, lrt_dot_comm]
theorem lrt_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := lrt_om_anti u u; linarith

theorem lrt_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)


theorem lrt_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => lrt_sgn k * v (lrt_sig k) := by
    funext v; exact lrt_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (lrt_sig k))

theorem lrt_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

theorem lrt_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (lrt_dH_contDiff H hH).clm_apply contDiff_const

theorem lrt_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := lrt_j0_contDiff.comp (lrt_grad_contDiff H hH)

theorem lrt_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp lrt_j0_contDiff).smul contDiff_const

theorem lrt_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (lrt_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [lrt_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact lrt_liouvilleCLM_contDiff.clm_apply (lrt_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (lrt_hamVF_contDiff H hH.1).contDiffAt

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem lrt_fderiv_apply_eq (e : ℂ → V 1) (z w : ℂ) :
    fderiv ℝ e z w = w.re • ds e z + w.im • dt e z := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  rfl

theorem lrt_eventually_reeb_notMem (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (h0 : charField e z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, reeb H (e z) ∉ Set.range (fderiv ℝ e z) := by
  obtain ⟨hC, -, hmaps, -, hinj⟩ := he
  have hx₀ : e z₀ ∈ energySurface H := hmaps hz₀
  obtain ⟨-, hR1, -, -⟩ := lrt_reeb_spec H hH (e z₀) hx₀
  set f : ℂ → Fin 3 → V 1 := fun z => ![ds e z, dt e z, reeb H (e z)] with hf
  have hd : ∀ c : ℂ, Continuous fun z => fderiv ℝ e z c := fun c =>
    (hC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hr : ContinuousAt (fun z => reeb H (e z)) z₀ :=
    (lrt_reeb_contDiffAt H hH _ hx₀).continuousAt.comp hC.continuous.continuousAt
  have hfc : ContinuousAt f z₀ := by
    refine continuousAt_pi.2 (fun i => ?_)
    fin_cases i
    · simpa [hf, ds] using (hd 1).continuousAt
    · simpa [hf, dt] using (hd Complex.I).continuousAt
    · simpa [hf] using hr
  have hs : liouville (e z₀) (ds e z₀) = 0 := by
    have := congrArg Complex.im h0; simpa [charField] using this
  have ht : liouville (e z₀) (dt e z₀) = 0 := by
    have := congrArg Complex.re h0; simpa [charField] using this
  have hli : LinearIndependent ℝ (f z₀) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hf] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have h2 : g 2 = 0 := by
      have := congrArg (liouvilleCLM (e z₀)) hg
      simp only [map_add, map_smul, map_zero, lrt_liouvilleCLM_apply, smul_eq_mul] at this
      simp only [hs, ht, hR1, mul_zero, zero_add, mul_one] at this
      exact this
    have hw : fderiv ℝ e z₀ (⟨g 0, g 1⟩ : ℂ) = 0 := by
      rw [lrt_fderiv_apply_eq]
      rw [h2, zero_smul, add_zero] at hg
      simpa using hg
    have hz := hinj z₀ hz₀ (hw.trans (map_zero _).symm)
    have h0' := congrArg Complex.re hz
    have h1' := congrArg Complex.im hz
    simp only [Complex.zero_re, Complex.zero_im] at h0' h1'
    intro i
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2
  filter_upwards [hfc.eventually hli.eventually] with z hz
  rintro ⟨w, hw⟩
  rw [lrt_fderiv_apply_eq] at hw
  have := Fintype.linearIndependent_iff.1 hz ![w.re, w.im, -1] (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← hw]; simp)
  have h2 := this 2
  simp at h2

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (h0 : charField e z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, reeb H (e z) ∉ Set.range (fderiv ℝ e z) :=
  lrt_eventually_reeb_notMem H hH e ρ he z₀ hz₀ h0
