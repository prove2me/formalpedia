-- Prove2me | solution 1 for MindUploadingTheory.finite_contracting_stationary_law
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T05:10:07.79694+00:00
-- url     : https://prove2.me/submissions/fe5d2d16-2bfb-4ef9-90e2-feb588579df9

import Definitions.hex_ea.hex_a0.Def_MUT_LongRunLaws
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators
open MindUploadingTheory

namespace P2MAux

variable {X : Type} [Fintype X]

lemma tv_triangle (p q r : X → ℝ) : finiteTV p r ≤ finiteTV p q + finiteTV q r := by
  unfold finiteTV
  rw [← add_div, ← Finset.sum_add_distrib]
  gcongr with x
  calc |p x - r x| = |(p x - q x) + (q x - r x)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

lemma tv_comm (p q : X → ℝ) : finiteTV p q = finiteTV q p := by
  unfold finiteTV; congr 1; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

lemma tv_nonneg (p q : X → ℝ) : 0 ≤ finiteTV p q := by
  unfold finiteTV; positivity

lemma tv_self (p : X → ℝ) : finiteTV p p = 0 := by
  simp [finiteTV]

lemma eq_of_tv_eq_zero {p q : X → ℝ} (h : finiteTV p q = 0) : p = q := by
  unfold finiteTV at h
  have hs : ∑ x, |p x - q x| = 0 := by linarith
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (p x - q x))).mp hs x
    (Finset.mem_univ x)
  linarith [abs_eq_zero.mp this]

lemma out_sum (P : X → X → ℝ) (hP : ∀ x, IsFiniteLaw (P x)) (a : X → ℝ) :
    ∑ y, finiteChannelOutput a P y = ∑ x, a x := by
  unfold finiteChannelOutput
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, (hP x).2, mul_one]

lemma out_law (P : X → X → ℝ) (hP : ∀ x, IsFiniteLaw (P x)) {a : X → ℝ}
    (ha : IsFiniteLaw a) : IsFiniteLaw (finiteChannelOutput a P) := by
  refine ⟨fun y => ?_, by rw [out_sum P hP, ha.2]⟩
  unfold finiteChannelOutput
  exact Finset.sum_nonneg fun x _ => mul_nonneg (ha.1 x) ((hP x).1 y)

lemma iter_law (P : X → X → ℝ) (hP : ∀ x, IsFiniteLaw (P x)) {a : X → ℝ}
    (ha : IsFiniteLaw a) : ∀ t, IsFiniteLaw (iterateFiniteKernel P a t)
  | 0 => ha
  | t+1 => out_law P hP (iter_law P hP ha t)

lemma iter_succ (P : X → X → ℝ) (a : X → ℝ) (t : ℕ) :
    iterateFiniteKernel P a (t+1) = finiteChannelOutput (iterateFiniteKernel P a t) P := rfl

lemma iter_stat (P : X → X → ℝ) {pi : X → ℝ} (h : IsFiniteStationary P pi) :
    ∀ t, iterateFiniteKernel P pi t = pi
  | 0 => rfl
  | t+1 => by rw [iter_succ, iter_stat P h t, h.2]

/-- Dobrushin contraction. -/
lemma contract (P : X → X → ℝ) (rho : ℝ) (hrows : ∀ x y, finiteTV (P x) (P y) ≤ rho)
    (a b : X → ℝ) (hab : ∑ x, a x = ∑ x, b x) :
    finiteTV (finiteChannelOutput a P) (finiteChannelOutput b P) ≤ rho * finiteTV a b := by
  set d : X → ℝ := fun x => a x - b x with hd
  set dp : X → ℝ := fun x => max (d x) 0 with hdp
  set dm : X → ℝ := fun x => max (-d x) 0 with hdm
  have hdp0 : ∀ x, 0 ≤ dp x := fun x => le_max_right _ _
  have hdm0 : ∀ x, 0 ≤ dm x := fun x => le_max_right _ _
  have hdsplit : ∀ x, d x = dp x - dm x := fun x => (max_zero_sub_eq_self (d x)).symm
  have habs : ∀ x, |d x| = dp x + dm x := fun x => (max_zero_add_max_neg_zero_eq_abs_self (d x)).symm
  have hsumd : ∑ x, d x = 0 := by
    simp only [hd, Finset.sum_sub_distrib, hab, sub_self]
  set m : ℝ := ∑ x, dp x with hm
  have hsumdm : ∑ x, dm x = m := by
    have : ∑ x, d x = ∑ x, dp x - ∑ x, dm x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => hdsplit x
    linarith
  have htv : finiteTV a b = m := by
    unfold finiteTV
    have : ∑ x, |a x - b x| = ∑ x, dp x + ∑ x, dm x := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => habs x
    rw [this, hsumdm]; ring
  set D : X → ℝ := fun y => ∑ x, d x * P x y with hD
  have hDout : ∀ y, finiteChannelOutput a P y - finiteChannelOutput b P y = D y := by
    intro y; unfold finiteChannelOutput
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hd]; ring
  have hident : ∀ y, m * D y = ∑ x, ∑ z, dp x * dm z * (P x y - P z y) := by
    intro y
    have e1 : ∑ x, ∑ z, dp x * dm z * (P x y - P z y)
        = (∑ x, dp x * P x y) * (∑ z, dm z) - (∑ x, dp x) * (∑ z, dm z * P z y) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : D y = ∑ x, dp x * P x y - ∑ z, dm z * P z y := by
      simp only [hD]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hdsplit x]; ring
    rw [e1, e2, hsumdm, ← hm]; ring
  have hrow : ∀ x z, ∑ y, |P x y - P z y| ≤ 2 * rho := by
    intro x z; have := hrows x z; unfold finiteTV at this; linarith
  have hbound : m * ∑ y, |D y| ≤ 2 * rho * m ^ 2 := by
    calc m * ∑ y, |D y| = ∑ y, |m * D y| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun x _ => hdp0 x)]
      _ ≤ ∑ y, ∑ x, ∑ z, dp x * dm z * |P x y - P z y| := by
          gcongr with y
          rw [hident y]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          gcongr with x
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hdp0 x) (hdm0 z))]
      _ = ∑ x, ∑ z, dp x * dm z * ∑ y, |P x y - P z y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ x, ∑ z, dp x * dm z * (2 * rho) := by
          gcongr with x _ z
          exact hrow x z
      _ = 2 * rho * m ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsumdm, ← Finset.sum_mul, ← hm]; ring
  rw [htv]
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ => hdp0 x
  have hLHS : finiteTV (finiteChannelOutput a P) (finiteChannelOutput b P) = (∑ y, |D y|) / 2 := by
    unfold finiteTV; congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [hDout y]
  rw [hLHS]
  rcases hm0.eq_or_lt with h0 | hpos
  · -- m = 0 : everything vanishes
    have hdp_zero : ∀ x, dp x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hdp0 x)).mp h0.symm x (Finset.mem_univ x)
    have hdm_zero : ∀ x, dm x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hdm0 x)).mp (hsumdm.trans h0.symm) x
        (Finset.mem_univ x)
    have hD0 : ∀ y, D y = 0 := by
      intro y; simp only [hD]
      exact Finset.sum_eq_zero fun x _ => by rw [hdsplit x, hdp_zero x, hdm_zero x]; ring
    simp [hD0, ← h0]
  · have : ∑ y, |D y| ≤ 2 * rho * m := by
      have h2 : m * ∑ y, |D y| ≤ m * (2 * rho * m) := by nlinarith
      exact le_of_mul_le_mul_left h2 hpos
    linarith

/-- One-step perturbation. -/
lemma perturb (P Q : X → X → ℝ) (delta : ℝ) (hlocal : ∀ x, finiteTV (P x) (Q x) ≤ delta)
    {b : X → ℝ} (hb : IsFiniteLaw b) :
    finiteTV (finiteChannelOutput b P) (finiteChannelOutput b Q) ≤ delta := by
  have hrow : ∀ x, ∑ y, |P x y - Q x y| ≤ 2 * delta := by
    intro x; have := hlocal x; unfold finiteTV at this; linarith
  have key : ∑ y, |finiteChannelOutput b P y - finiteChannelOutput b Q y|
      ≤ ∑ x, b x * (2 * delta) := by
    calc ∑ y, |finiteChannelOutput b P y - finiteChannelOutput b Q y|
        = ∑ y, |∑ x, b x * (P x y - Q x y)| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold finiteChannelOutput
          rw [← Finset.sum_sub_distrib]
          simp only [mul_sub]
      _ ≤ ∑ y, ∑ x, b x * |P x y - Q x y| := by
          gcongr with y
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hb.1 x)]
      _ = ∑ x, b x * ∑ y, |P x y - Q x y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ x, b x * (2 * delta) := by
          gcongr with x
          · exact hb.1 x
          · exact hrow x
  rw [← Finset.sum_mul, hb.2, one_mul] at key
  unfold finiteTV
  linarith

end P2MAux


open Filter Topology in
theorem solution {X : Type} [Fintype X] [Nonempty X]
    (P : X → X → ℝ) (rho : ℝ) (hrho : 0 ≤ rho ∧ rho < 1)
    (hP : ∀ x, IsFiniteLaw (P x))
    (hrows : ∀ x y, finiteTV (P x) (P y) ≤ rho) :
    ∃ pi : X → ℝ, IsFiniteStationary P pi ∧
      (∀ nu, IsFiniteStationary P nu → nu = pi) ∧
      (∀ mu, IsFiniteLaw mu → ∀ t : ℕ,
        finiteTV (iterateFiniteKernel P mu t) pi ≤ rho^t * finiteTV mu pi) := by
  -- contraction between laws
  have con : ∀ a b : X → ℝ, IsFiniteLaw a → IsFiniteLaw b →
      finiteTV (finiteChannelOutput a P) (finiteChannelOutput b P) ≤ rho * finiteTV a b :=
    fun a b ha hb => P2MAux.contract P rho hrows a b (by rw [ha.2, hb.2])
  -- existence of a stationary law
  have hex : ∃ pi : X → ℝ, IsFiniteStationary P pi := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    set mu0 : X → ℝ := P x0
    have hmu0 : IsFiniteLaw mu0 := hP x0
    set a : ℕ → X → ℝ := fun n => iterateFiniteKernel P mu0 n with ha
    have hlaw : ∀ n, IsFiniteLaw (a n) := P2MAux.iter_law P hP hmu0
    set C : ℝ := finiteTV (a 1) (a 0)
    have hgeo : ∀ n, finiteTV (a (n+1)) (a n) ≤ C * rho ^ n := by
      intro n
      induction n with
      | zero => simp [C]
      | succ n ih =>
        have h := con (a (n+1)) (a n) (hlaw (n+1)) (hlaw n)
        calc finiteTV (a (n+1+1)) (a (n+1))
            = finiteTV (finiteChannelOutput (a (n+1)) P) (finiteChannelOutput (a n) P) := rfl
          _ ≤ rho * finiteTV (a (n+1)) (a n) := h
          _ ≤ rho * (C * rho ^ n) := by gcongr; exact hrho.1
          _ = C * rho ^ (n+1) := by ring
    have hcoord : ∀ n x, |a (n+1) x - a n x| ≤ 2 * finiteTV (a (n+1)) (a n) := by
      intro n x
      unfold finiteTV
      have := Finset.single_le_sum (f := fun x => |a (n+1) x - a n x|)
        (fun x _ => abs_nonneg _) (Finset.mem_univ x)
      linarith
    have hdist : ∀ n, dist (a n) (a (n+1)) ≤ (2 * C) * rho ^ n := by
      intro n
      have hC : 0 ≤ C := P2MAux.tv_nonneg _ _
      refine (dist_pi_le_iff (mul_nonneg (by linarith) (pow_nonneg hrho.1 n))).mpr fun x => ?_
      rw [Real.dist_eq, abs_sub_comm]
      calc |a (n+1) x - a n x| ≤ 2 * finiteTV (a (n+1)) (a n) := hcoord n x
        _ ≤ 2 * (C * rho ^ n) := by gcongr; exact hgeo n
        _ = 2 * C * rho ^ n := by ring
    have hcauchy : CauchySeq a := cauchySeq_of_le_geometric rho (2 * C) hrho.2 hdist
    obtain ⟨pi, hpi⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hcoordlim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (pi x)) :=
      fun x => (continuous_apply x).continuousAt.tendsto.comp hpi
    refine ⟨pi, ⟨fun x => ?_, ?_⟩, ?_⟩
    · exact ge_of_tendsto' (hcoordlim x) fun n => (hlaw n).1 x
    · have h1 : Tendsto (fun n => ∑ x, a n x) atTop (𝓝 (∑ x, pi x)) :=
        tendsto_finsetSum _ fun x _ => hcoordlim x
      have h2 : (fun n => ∑ x, a n x) = fun _ => (1:ℝ) := funext fun n => (hlaw n).2
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · funext y
      have h1 : Tendsto (fun n => a (n+1) y) atTop (𝓝 (pi y)) :=
        (tendsto_add_atTop_iff_nat 1).mpr (hcoordlim y)
      have h2 : Tendsto (fun n => a (n+1) y) atTop (𝓝 (finiteChannelOutput pi P y)) := by
        have : (fun n => a (n+1) y) = fun n => ∑ x, a n x * P x y := rfl
        rw [this]
        exact tendsto_finsetSum _ fun x _ => (hcoordlim x).mul_const _
      exact tendsto_nhds_unique h2 h1
  obtain ⟨pi, hpi⟩ := hex
  refine ⟨pi, hpi, fun nu hnu => ?_, fun mu hmu t => ?_⟩
  · have h := con nu pi hnu.1 hpi.1
    rw [hnu.2, hpi.2] at h
    have h0 : finiteTV nu pi = 0 := by
      have := P2MAux.tv_nonneg nu pi
      nlinarith [hrho.2]
    exact P2MAux.eq_of_tv_eq_zero h0
  · induction t with
    | zero => show finiteTV mu pi ≤ _; simp
    | succ t ih =>
      have h := con _ _ (P2MAux.iter_law P hP hmu t) hpi.1
      rw [hpi.2] at h
      calc finiteTV (iterateFiniteKernel P mu (t+1)) pi
          ≤ rho * finiteTV (iterateFiniteKernel P mu t) pi := h
        _ ≤ rho * (rho ^ t * finiteTV mu pi) := by gcongr; exact hrho.1
        _ = rho ^ (t+1) * finiteTV mu pi := by ring
