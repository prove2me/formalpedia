-- Prove2me | solution 1 for InfoCausalityTLM.eq_A11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:52:39.954132+00:00
-- url     : https://prove2.me/submissions/e8f73df7-4961-4ca6-a29b-4a89c90d7c19

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol

namespace InfoCausalityTLM

open Filter
open scoped Topology

theorem probabilityA (P : Behaviour) (hP : IsNSBox P) (a x y : Fin 2) :
    (∑ b, P a b x y) = margA P a x := by
  fin_cases y
  · rfl
  · exact (hP.noSignalingA a x).symm

theorem probabilityB (P : Behaviour) (hP : IsNSBox P) (b x y : Fin 2) :
    (∑ a, P a b x y) = margB P b y := by
  fin_cases x
  · rfl
  · exact (hP.noSignalingB b y).symm

theorem margA_sum (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x = 1 := hP.normalized x 0

theorem margB_sum (P : Behaviour) (hP : IsNSBox P) (y : Fin 2) :
    ∑ b, margB P b y = 1 := by
  unfold margB
  rw [Finset.sum_comm]
  exact hP.normalized 0 y

theorem margA_nonneg (P : Behaviour) (hP : IsNSBox P) (a x : Fin 2) :
    0 ≤ margA P a x := Finset.sum_nonneg fun b _ => hP.nonneg a b x 0

theorem margB_pos (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (b y : Fin 2) : 0 < margB P b y := by
  have hsum := margB_sum P hP y
  have hb := abs_lt.mp (hB y)
  simp only [corrB, Fin.sum_univ_two] at hb
  norm_num [sgn] at hb
  rw [Fin.sum_univ_two] at hsum
  fin_cases b
  · change 0 < margB P 0 y
    linarith [hb.1]
  · change 0 < margB P 1 y
    linarith [hb.2]

theorem variance_pos {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  rw [← sq_abs]
  have := abs_nonneg s
  nlinarith

theorem corrA_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrA P x = (P 0 0 x y + P 0 1 x y) - (P 1 0 x y + P 1 1 x y) := by
  simp only [corrA, ← probabilityA P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrB_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrB P y = (P 0 0 x y + P 1 0 x y) - (P 0 1 x y + P 1 1 x y) := by
  simp only [corrB, ← probabilityB P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrAB_entries (P : Behaviour) (x y : Fin 2) :
    corrAB P x y = P 0 0 x y - P 0 1 x y - P 1 0 x y + P 1 1 x y := by
  have h : (1 : Fin 2) + 1 = 0 := by decide
  norm_num [corrAB, Fin.sum_univ_two, h, sgn]
  <;> ring

theorem abs_D_le_one (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (x y : Fin 2) : |D P x y| ≤ 1 := by
  have ha := variance_pos (hnd.1 x)
  have hb := variance_pos (hnd.2 y)
  have hr := mul_pos ha hb
  have hcov :
      (corrAB P x y - corrA P x * corrB P y) ^ 2 ≤
        (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
    rw [corrA_entries P hP x y, corrB_entries P hP x y, corrAB_entries]
    let a := P 0 0 x y
    let b := P 0 1 x y
    let c := P 1 0 x y
    let d := P 1 1 x y
    change (a - b - c + d - (a + b - (c + d)) * (a + c - (b + d))) ^ 2 ≤
      (1 - (a + b - (c + d)) ^ 2) * (1 - (a + c - (b + d)) ^ 2)
    have hs : a + b + (c + d) = 1 := by simpa [Fin.sum_univ_two, a, b, c, d] using hP.normalized x y
    have hsum : a + b + c + d = 1 := by linarith
    have hvarianceA : 1 - (a + b - (c + d)) ^ 2 = 4 * ((a + b) * (c + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hvarianceB : 1 - (a + c - (b + d)) ^ 2 = 4 * ((a + c) * (b + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hcovariance :
        a - b - c + d - (a + b - (c + d)) * (a + c - (b + d)) = 4 * (a*d - b*c) := by
      linear_combination -(a - b - c + d) * hsum
    rw [hvarianceA, hvarianceB, hcovariance]
    have hcalc :
        (4 * ((a + b) * (c + d))) * (4 * ((a + c) * (b + d))) - (4 * (a*d - b*c)) ^ 2 =
          16 * (a*b*c + a*b*d + a*c*d + b*c*d) * (a+b+c+d) := by ring
    rw [hsum, mul_one] at hcalc
    have ha' : 0 ≤ a := hP.nonneg 0 0 x y
    have hb' : 0 ≤ b := hP.nonneg 0 1 x y
    have hc' : 0 ≤ c := hP.nonneg 1 0 x y
    have hd' : 0 ≤ d := hP.nonneg 1 1 x y
    have hn : 0 ≤ 16 * (a*b*c + a*b*d + a*c*d + b*c*d) := by positivity
    linarith
  rw [D, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hr),
    one_mul]
  have hs := Real.sq_sqrt hr.le
  rw [← sq_abs] at hcov
  nlinarith [abs_nonneg (corrAB P x y - corrA P x * corrB P y), Real.sqrt_nonneg
    ((1 - corrA P x ^ 2) * (1 - corrB P y ^ 2))]

end InfoCausalityTLM

namespace InfoCausalityTLM

open Filter
open scoped Topology

@[simp] theorem bit_add_one_one : (1 : Fin 2) + 1 = 0 := by decide

@[simp] theorem bit_sign_zero : sgn (0 : Fin 2) = 1 := by norm_num [sgn]
@[simp] theorem bit_sign_one : sgn (1 : Fin 2) = -1 := by norm_num [sgn]
@[simp] theorem bit_sign_sq (b : Fin 2) : sgn b ^ 2 = 1 := by
  fin_cases b <;> norm_num [sgn]

theorem input_nonneg {ε : ℝ} (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (x0 x1 : Fin 2) :
    0 ≤ inputLaw ε x0 x1 := by
  fin_cases x0 <;> fin_cases x1 <;> norm_num [inputLaw, sgn] <;> linarith

theorem input_sum_row (ε : ℝ) (x0 : Fin 2) : ∑ x1, inputLaw ε x0 x1 = 1 / 2 := by
  fin_cases x0 <;> norm_num [Fin.sum_univ_two, inputLaw, sgn] <;> ring

theorem input_sum_all (ε : ℝ) : ∑ x0, ∑ x1, inputLaw ε x0 x1 = 1 := by
  simp only [input_sum_row]
  norm_num [Fin.sum_univ_two]

theorem channelA6_eventually (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, IsBinaryChannel (channelA6 e f) := by
  have he : ∀ x0 x1 a m, ∀ᶠ e : ℝ in 𝓝 0, 0 ≤ channelA6 e f x0 x1 a m := by
    intro x0 x1 a m
    have hc : ContinuousAt (fun e : ℝ => channelA6 e f x0 x1 a m) 0 := by
      unfold channelA6
      fun_prop
    apply (hc.eventually (Ioi_mem_nhds (a := (0 : ℝ)) ?_)).mono
    · exact fun _ h => le_of_lt h
    · simp [channelA6]
  have h := (Filter.eventually_all.mpr fun x0 =>
    Filter.eventually_all.mpr fun x1 => Filter.eventually_all.mpr fun a =>
      Filter.eventually_all.mpr fun m => he x0 x1 a m)
  filter_upwards [h] with e hp
  refine ⟨hp, ?_⟩
  intro x0 x1 a
  norm_num [channelA6, Fin.sum_univ_two, sgn]
  <;> ring

theorem centeredA_mean (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x * (sgn a - corrA P x) = 0 := by
  have hs := margA_sum P hP x
  norm_num [Fin.sum_univ_two, corrA, sgn] at hs ⊢
  linear_combination -(margA P 0 x - margA P 1 x) * hs

theorem centeredA_second (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x * (sgn a - corrA P x)^2 = 1 - corrA P x^2 := by
  have hs := margA_sum P hP x
  norm_num [Fin.sum_univ_two, corrA, sgn] at hs ⊢
  linear_combination ((margA P 0 x - margA P 1 x)^2 + 1) * hs

theorem centeredA_withB (P : Behaviour) (hP : IsNSBox P) (x y b : Fin 2) :
    ∑ a, (sgn a - corrA P x) * P a b x y =
      sgn b * (corrAB P x y - corrA P x * corrB P y) / 2 := by
  rw [corrAB_entries, corrB_entries P hP x y, corrA_entries P hP x y]
  have h := hP.normalized x y
  simp only [Fin.sum_univ_two] at h ⊢
  fin_cases b <;> norm_num [sgn] <;>
    first
    | linear_combination (-(P 0 0 x y + P 0 1 x y - (P 1 0 x y + P 1 1 x y)) / 2) * h
    | linear_combination ((P 0 0 x y + P 0 1 x y - (P 1 0 x y + P 1 1 x y)) / 2) * h

noncomputable def bobFactor (P : Behaviour) (b y : Fin 2) : ℝ :=
  sgn b * Real.sqrt (1 - corrB P y^2) / 2

theorem bobFactor_second (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (y : Fin 2) : ∑ b, (bobFactor P b y)^2 / margB P b y = 1 := by
  have h0 := margB_pos P hP hnd.2 0 y
  have h1 := margB_pos P hP hnd.2 1 y
  have hs := margB_sum P hP y
  rw [Fin.sum_univ_two] at hs
  have hr := Real.sq_sqrt (variance_pos (hnd.2 y)).le
  have hvar : 1 - corrB P y^2 = 4 * (margB P 0 y * margB P 1 y) := by
    simp only [corrB, Fin.sum_univ_two, bit_sign_zero, bit_sign_one]
    linear_combination -(margB P 0 y + margB P 1 y + 1) * hs
  have hout : Real.sqrt (1 - corrB P y^2)^2 = 4 * (margB P 0 y * margB P 1 y) :=
    hr.trans hvar
  rw [Fin.sum_univ_two]
  unfold bobFactor
  simp only [bit_sign_zero, bit_sign_one, one_mul, neg_one_mul, div_pow, neg_sq, hout]
  calc
    4 * (margB P 0 y * margB P 1 y) / 2 ^ 2 / margB P 0 y +
      4 * (margB P 0 y * margB P 1 y) / 2 ^ 2 / margB P 1 y =
        margB P 1 y + margB P 0 y := by field_simp; ring
    _ = 1 := by linarith

end InfoCausalityTLM

namespace InfoCausalityTLM

open Filter
open scoped Topology

noncomputable def lnMass (p : ℝ) : ℝ := p * Real.log p

noncomputable def binaryLnMass (w v e : ℝ) : ℝ :=
  lnMass ((w + e * v) / 2) + lnMass ((w - e * v) / 2)

private theorem deriv_lnMass_affine (w v e : ℝ) (h : w + e * v ≠ 0) :
    HasDerivAt (fun t => lnMass ((w + t * v) / 2))
      (v / 2 * (Real.log ((w + e * v) / 2) + 1)) e := by
  have hu : HasDerivAt (fun t : ℝ => (w + t * v) / 2) (v / 2) e := by
    simpa using (((hasDerivAt_id e).mul_const v).const_add w).div_const 2
  have hne : (w + e * v) / 2 ≠ 0 := div_ne_zero h (by norm_num)
  have hder := hu.mul ((Real.hasDerivAt_log hne).comp e hu)
  have heq :
      v / 2 * Real.log ((w + e * v) / 2) + (w + e * v) / 2 * (((w + e * v) / 2)⁻¹ * (v / 2)) =
        v / 2 * (Real.log ((w + e * v) / 2) + 1) := by
    rw [← mul_assoc, mul_inv_cancel₀ hne]
    ring
  change HasDerivAt (fun t => lnMass ((w + t * v) / 2)) _ e at hder
  exact heq ▸ hder

theorem binaryLnMass_limit (w v : ℝ) (hw : 0 ≤ w) (hv : w = 0 → v = 0) :
    Tendsto (fun e => (binaryLnMass w v e - binaryLnMass w v 0) / e ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (v ^ 2 / (2 * w))) := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    have hv0 := hv rfl
    subst v
    simp [binaryLnMass, lnMass]
  let diff := fun e => binaryLnMass w v e - binaryLnMass w v 0
  let d := fun e : ℝ =>
    v / 2 * (Real.log ((w + e * v) / 2) - Real.log ((w - e * v) / 2))
  have hnear : ∀ᶠ e : ℝ in 𝓝 0, w + e * v ≠ 0 ∧ w - e * v ≠ 0 := by
    have ha : ContinuousAt (fun e : ℝ => w + e * v) 0 := by fun_prop
    have hb : ContinuousAt (fun e : ℝ => w - e * v) 0 := by fun_prop
    exact (ha.eventually_ne (by simpa using hw.ne')).and
      (hb.eventually_ne (by simpa using hw.ne'))
  have hderiv : ∀ᶠ e : ℝ in 𝓝 0, HasDerivAt diff (d e) e := by
    filter_upwards [hnear] with e he
    have hp := deriv_lnMass_affine w v e he.1
    have hm := deriv_lnMass_affine w (-v) e (by simpa [sub_eq_add_neg] using he.2)
    simp only [mul_neg, ← sub_eq_add_neg] at hm
    have hh := (hp.add hm).sub_const (binaryLnMass w v 0)
    have heq : v / 2 * (Real.log ((w + e * v) / 2) + 1) +
        -v / 2 * (Real.log ((w - e * v) / 2) + 1) = d e := by
      unfold d
      ring
    change HasDerivAt diff _ e at hh
    exact heq ▸ hh
  have hzero : d 0 = 0 := by simp [d]
  have hd : HasDerivAt d (v ^ 2 / w) 0 := by
    have hp : HasDerivAt (fun e : ℝ => (w + e * v) / 2) (v / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add w).div_const 2
    have hm : HasDerivAt (fun e : ℝ => (w - e * v) / 2) (-v / 2) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) w).sub ((hasDerivAt_id 0).mul_const v)).div_const 2
    have hne : w / 2 ≠ 0 := by positivity
    have hp' := (Real.hasDerivAt_log (x := (w + 0 * v) / 2) (by simpa using hne)).comp 0 hp
    have hm' := (Real.hasDerivAt_log (x := (w - 0 * v) / 2) (by simpa using hne)).comp 0 hm
    have hh := (hp'.sub hm').const_mul (v / 2)
    have heq : v / 2 * (((w + 0 * v) / 2)⁻¹ * (v / 2) -
        ((w - 0 * v) / 2)⁻¹ * (-v / 2)) = v ^ 2 / w := by
      simp only [zero_mul, add_zero, sub_zero]
      rw [inv_div]
      ring
    change HasDerivAt d _ 0 at hh
    exact heq ▸ hh
  have hratio : Tendsto (fun e => d e / (2 * e)) (𝓝[>] (0 : ℝ)) (𝓝 (v ^ 2 / (2 * w))) := by
    have h := hd.tendsto_slope_zero_right
    simp only [zero_add, hzero, sub_zero, smul_eq_mul] at h
    convert h.div_const 2 using 1
    · ext e
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · ring
  have hdt : Tendsto diff (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := (hderiv.self_of_nhds).continuousAt
    simpa [ContinuousAt, diff] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have hb : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := d) (g' := fun e => 2 * e) (a := 0)
  · exact hderiv.filter_mono nhdsWithin_le_nhds
  · exact Filter.Eventually.of_forall fun e => by
      have hh : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * e ^ (2 - 1) * 1) e :=
        (hasDerivAt_id e).pow 2
      simpa using hh
  · exact hb.mono fun e he => by positivity
  · exact hdt
  · have hp : ContinuousAt (fun e : ℝ => e ^ 2) 0 := by fun_prop
    simpa using hp.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  · exact hratio

end InfoCausalityTLM

namespace InfoCausalityTLM

open Filter
open scoped Topology

noncomputable def cell (w v e : ℝ) (m : Fin 2) : ℝ :=
  (w + sgn m * e * v) / 2

theorem sum_cell (w v e : ℝ) : (∑ m, cell w v e m) = w := by
  norm_num [cell, Fin.sum_univ_two, sgn]
  <;> ring

theorem cell_sum {I : Type} [Fintype I] (w v : I → ℝ) (e : ℝ) (m : Fin 2) :
    (∑ i, cell (w i) (v i) e m) = cell (∑ i, w i) (∑ i, v i) e m := by
  simp only [cell, add_div, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]

theorem entropy_times_log {I : Type} [Fintype I] (p : I → ℝ) :
    FuchsVdGraaf.entropy p * Real.log 2 = -∑ x, lnMass (p x) := by
  rw [FuchsVdGraaf.entropy, neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [lnMass, Real.logb, mul_assoc, div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one
    (by norm_num) (by norm_num))]

theorem entropy_cells {I : Type} [Fintype I] (w v : I → ℝ) (e : ℝ) :
    FuchsVdGraaf.entropy (fun z : I × Fin 2 => cell (w z.1) (v z.1) e z.2) * Real.log 2 =
      -∑ i, binaryLnMass (w i) (v i) e := by
  rw [entropy_times_log, Fintype.sum_prod_type]
  simp [cell, binaryLnMass, Fin.sum_univ_two, sgn, sub_eq_add_neg, mul_assoc]

theorem lnMass_mul (a b : ℝ) : lnMass (a*b) = lnMass a * b + a * lnMass b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [lnMass]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [lnMass]
  rw [lnMass, Real.log_mul ha hb]
  unfold lnMass
  ring

theorem binaryLnMass_zero (w v : ℝ) : binaryLnMass w v 0 = lnMass w - w / 2 * (2 * Real.log 2) := by
  simp only [binaryLnMass, zero_mul, add_zero, sub_zero]
  rw [div_eq_mul_inv, lnMass_mul]
  simp only [lnMass, Real.log_inv]
  ring

theorem sum_cell_lnMass (w v e : ℝ) :
    (∑ m, lnMass (cell w v e m)) = binaryLnMass w v e := by
  norm_num [Fin.sum_univ_two, cell, sgn, binaryLnMass, sub_eq_add_neg]

/-- The change in mutual information when a binary transcript is perturbed. -/
theorem mi_binary_change {I B : Type} [Fintype I] [Fintype B]
    (w v : I → B → ℝ) (e : ℝ) :
    (mutualInfo (fun i (mb : Fin 2 × B) => cell (w i mb.2) (v i mb.2) e mb.1) -
      mutualInfo (fun i (mb : Fin 2 × B) => cell (w i mb.2) (v i mb.2) 0 mb.1)) * Real.log 2 =
    (∑ i, ∑ b, (binaryLnMass (w i b) (v i b) e - binaryLnMass (w i b) (v i b) 0)) -
      ∑ b, (binaryLnMass (∑ i, w i b) (∑ i, v i b) e -
        binaryLnMass (∑ i, w i b) (∑ i, v i b) 0) := by
  unfold mutualInfo
  simp only [sub_mul, add_mul, entropy_times_log]
  simp only [Fintype.sum_prod_type, cell_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))) (t := (Finset.univ : Finset B))]
  simp only [sum_cell, sum_cell_lnMass, Finset.sum_sub_distrib]
  abel

/-- The change in conditional mutual information when a binary transcript is perturbed. -/
theorem cmi_binary_change {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
    (w v : I → B → J → ℝ) (e : ℝ) :
    (condMutualInfo (fun i (mb : Fin 2 × B) j => cell (w i mb.2 j) (v i mb.2 j) e mb.1) -
      condMutualInfo (fun i (mb : Fin 2 × B) j => cell (w i mb.2 j) (v i mb.2 j) 0 mb.1)) *
        Real.log 2 =
    (∑ i, ∑ b, ∑ j, (binaryLnMass (w i b j) (v i b j) e -
        binaryLnMass (w i b j) (v i b j) 0)) -
      ∑ b, ∑ j, (binaryLnMass (∑ i, w i b j) (∑ i, v i b j) e -
        binaryLnMass (∑ i, w i b j) (∑ i, v i b j) 0) := by
  unfold condMutualInfo
  simp only [sub_mul, add_mul, entropy_times_log, Fintype.sum_prod_type, cell_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))) (t := (Finset.univ : Finset B)), Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))) (t := (Finset.univ : Finset J)),
    sum_cell, sum_cell_lnMass, Finset.sum_sub_distrib]
  abel

theorem sum_lnMass_mul {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) :
    (∑ x, ∑ y, lnMass (p x * q y)) =
      (∑ x, lnMass (p x)) * (∑ y, q y) + (∑ x, p x) * (∑ y, lnMass (q y)) := by
  simp only [lnMass_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem mi_independent {I T : Type} [Fintype I] [Fintype T]
    (p : I → ℝ) (q : T → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ t, q t = 1) :
    mutualInfo (fun i t => p i * q t) = 0 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  apply (mul_right_cancel₀ hlog)
  unfold mutualInfo
  simp only [sub_mul, add_mul, entropy_times_log, Fintype.sum_prod_type, zero_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hp, hq, one_mul, mul_one,
    sum_lnMass_mul]
  ring

theorem cmi_independent {I T J : Type} [Fintype I] [Fintype T] [Fintype J]
    (p : I → J → ℝ) (q : T → ℝ) (hq : ∑ t, q t = 1) :
    condMutualInfo (fun i t j => p i j * q t) = 0 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  apply (mul_right_cancel₀ hlog)
  unfold condMutualInfo
  simp only [sub_mul, add_mul, entropy_times_log, Fintype.sum_prod_type, zero_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul, mul_one]
  rw [Finset.sum_comm (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset J))]
  have hswap : (∑ i, ∑ t : T, ∑ j, lnMass (p i j * q t)) =
      ∑ i, ∑ j, ∑ t, lnMass (p i j * q t) := by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, sum_lnMass_mul]
  simp only [hq, mul_one]
  have hz : (∑ j, ∑ i, p i j) = ∑ i, ∑ j, p i j := Finset.sum_comm
  have ht : (∑ i, ∑ j, ∑ t, lnMass (p i j * q t)) =
      (∑ i, ∑ j, lnMass (p i j)) + (∑ i, ∑ j, p i j) * (∑ t, lnMass (q t)) := by
    simp only [lnMass_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hq, mul_one]
  rw [ht, hz]
  ring

theorem channel_at_zero (f : Fin 2 → Fin 2 → Fin 2 → ℝ) (x0 x1 a m : Fin 2) :
    channelA6 0 f x0 x1 a m = 1/2 := by simp [channelA6]

theorem ic_at_zero (P : Behaviour) (hP : IsNSBox P) (ε : ℝ)
    (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    gicLHS P ε (channelA6 0 f) = 0 ∧ gicRHS P ε (channelA6 0 f) = 0 := by
  unfold gicLHS gicRHS
  have h00 : (fun (x0 : Fin 2) (mb : Fin 2 × Fin 2) =>
      ∑ x1, ∑ a, protocolLaw P ε (channelA6 0 f) 0 x0 x1 a mb.2 mb.1) =
        fun (_ : Fin 2) (mb : Fin 2 × Fin 2) => (1/2) * (margB P mb.2 0 / 2) := by
    funext x0 mb
    simp only [protocolLaw, channel_at_zero, ← Finset.sum_mul, ← Finset.mul_sum,
      probabilityB P hP, input_sum_row]
    ring
  have h10 : (fun (x1 : Fin 2) (mb : Fin 2 × Fin 2) (x0 : Fin 2) =>
      ∑ a, protocolLaw P ε (channelA6 0 f) 1 x0 x1 a mb.2 mb.1) =
        fun (x1 : Fin 2) (mb : Fin 2 × Fin 2) (x0 : Fin 2) =>
          inputLaw ε x0 x1 * (margB P mb.2 1 / 2) := by
    funext x1 mb x0
    simp only [protocolLaw, channel_at_zero, ← Finset.sum_mul, ← Finset.mul_sum,
      probabilityB P hP]
    ring
  have hq (y : Fin 2) : (∑ mb : Fin 2 × Fin 2, margB P mb.2 y / 2) = 1 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two]
    have hh := margB_sum P hP y
    rw [Fin.sum_univ_two] at hh
    linarith
  rw [h00, h10, mi_independent _ _ (by norm_num [Fin.sum_univ_two]) (hq 0),
    cmi_independent _ _ (hq 1), add_zero]
  simp only [channel_at_zero]
  exact ⟨True.intro, mi_independent _ _
    (by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, margA_sum P hP, mul_one, input_sum_all])
    (by norm_num [Fin.sum_univ_two])⟩

/-- Mutual information with a binary output, centered at the uniform channel. -/
theorem mi_bit_change {I : Type} [Fintype I] (w v : I → ℝ) (e : ℝ) :
    (mutualInfo (fun i m => cell (w i) (v i) e m) -
      mutualInfo (fun i m => cell (w i) (v i) 0 m)) * Real.log 2 =
    (∑ i, (binaryLnMass (w i) (v i) e - binaryLnMass (w i) (v i) 0)) -
      (binaryLnMass (∑ i, w i) (∑ i, v i) e -
        binaryLnMass (∑ i, w i) (∑ i, v i) 0) := by
  unfold mutualInfo
  simp only [sub_mul, add_mul, entropy_times_log, Fintype.sum_prod_type, sum_cell, cell_sum,
    sum_cell_lnMass, Finset.sum_sub_distrib]
  abel

noncomputable def entropyCoefficient (w v e : ℝ) : ℝ :=
  2 * (binaryLnMass w v e - binaryLnMass w v 0) / e^2

theorem entropyCoefficient_limit (w v : ℝ) (hw : 0 ≤ w) (hv : w = 0 → v = 0) :
    Tendsto (entropyCoefficient w v) (𝓝[>] (0 : ℝ)) (𝓝 (v^2/w)) := by
  convert (binaryLnMass_limit w v hw hv).const_mul 2 using 1
  · funext e
    simp [entropyCoefficient, mul_div_assoc]
  · ring

theorem term_ratio (p w v : ℝ) : (p*v)^2 / (p*w) = p * (v^2 / w) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  field_simp
  <;> ring

theorem weighted_protocol_cell (P : Behaviour) (hP : IsNSBox P) (ε e : ℝ)
    (f : Fin 2 → Fin 2 → Fin 2 → ℝ) (x0 x1 y b m : Fin 2) :
    (∑ a, protocolLaw P ε (channelA6 e f) y x0 x1 a b m) =
      cell (inputLaw ε x0 x1 * margB P b y)
        (inputLaw ε x0 x1 * ∑ a, f x0 x1 a * P a b (x0+x1) y) e m := by
  unfold protocolLaw channelA6 cell
  calc
    _ = inputLaw ε x0 x1 * ((∑ a, P a b (x0+x1) y)/2 +
        (sgn m * (e/2)) * ∑ a, f x0 x1 a * P a b (x0+x1) y) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    _ = _ := by rw [probabilityB P hP]; ring

end InfoCausalityTLM

namespace InfoCausalityTLM
open Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem _root_.solution (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (ε : ℝ) (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hIC : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      gicLHS P ε (channelA6 e f) ≤ gicRHS P ε (channelA6 e f)) :
    let χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      (fun x0 x1 y b => ∑ a, f x0 x1 a * P a b (x0 + x1) y);
    let condX : Fin 2 → Fin 2 → ℝ :=
      (fun x0 x1 => inputLaw ε x0 x1 / ∑ x1', inputLaw ε x0 x1');
    -(∑ b, (∑ x0, ∑ x1, χ x0 x1 0 b * inputLaw ε x0 x1) ^ 2 / margB P b 0)
      + 1 / 2 * ∑ x0, ∑ b, ∑ y, sgn y * (∑ x1, χ x0 x1 y b * condX x0 x1) ^ 2 / margB P b y
      + ∑ x0, ∑ x1, inputLaw ε x0 x1 * ∑ b, χ x0 x1 1 b ^ 2 / margB P b 1
    ≤ -(∑ x0, ∑ x1, ∑ a, f x0 x1 a * margA P a (x0 + x1) * inputLaw ε x0 x1) ^ 2
      + ∑ x0, ∑ x1, ∑ a, margA P a (x0 + x1) * inputLaw ε x0 x1 * f x0 x1 a ^ 2 := by
  dsimp
  let p := inputLaw ε
  let r : Fin 2 × Fin 2 × Fin 2 → ℝ :=
    fun a => p a.1 a.2.1 * margA P a.2.2 (a.1 + a.2.1)
  let s : Fin 2 × Fin 2 × Fin 2 → ℝ := fun a => r a * f a.1 a.2.1 a.2.2
  let χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun x0 x1 y b => ∑ a, f x0 x1 a * P a b (x0 + x1) y
  let v : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun y x0 x1 b => p x0 x1 * χ x0 x1 y b
  let V : Fin 2 → Fin 2 → Fin 2 → ℝ := fun y x0 b => ∑ x1, v y x0 x1 b
  let T : Fin 2 → ℝ := fun b => ∑ x0, V 0 x0 b
  let E := entropyCoefficient
  have hrn (a) : 0 ≤ r a := mul_nonneg (input_nonneg hε0 hε1 _ _) (margA_nonneg P hP _ _)
  have hpn (x0 x1) : 0 ≤ p x0 x1 := input_nonneg hε0 hε1 _ _
  have hBp (b y) : 0 < margB P b y := margB_pos P hP hB b y
  have hsumr : ∑ a, r a = 1 := by
    simp only [r, Fintype.sum_prod_type, ← Finset.mul_sum, margA_sum P hP, p, mul_one, input_sum_all]
  have hcell (e : ℝ) (y x0 x1 b m : Fin 2) :
      (∑ a, protocolLaw P ε (channelA6 e f) y x0 x1 a b m) =
        cell (p x0 x1 * margB P b y) (v y x0 x1 b) e m :=
    weighted_protocol_cell P hP ε e f x0 x1 y b m
  have hsumcell (e : ℝ) (y x0 b m : Fin 2) :
      (∑ x1, ∑ a, protocolLaw P ε (channelA6 e f) y x0 x1 a b m) =
        cell (margB P b y / 2) (V y x0 b) e m := by
    simp only [hcell, cell_sum, ← Finset.sum_mul, p, input_sum_row, one_div, V]
    ring_nf
  have hz := ic_at_zero P hP ε f
  have hleft (e : ℝ) :
      2 * (gicLHS P ε (channelA6 e f) * Real.log 2) / e^2 =
        (∑ x0, ∑ b, E (margB P b 0 / 2) (V 0 x0 b) e) -
        (∑ b, E (margB P b 0) (T b) e) +
        (∑ x0, ∑ x1, ∑ b, E (p x0 x1 * margB P b 1) (v 1 x0 x1 b) e) -
        (∑ x0, ∑ b, E (margB P b 1 / 2) (V 1 x0 b) e) := by
    have hML (t : ℝ) :
        gicLHS P ε (channelA6 t f) =
          mutualInfo (fun x0 (mb : Fin 2 × Fin 2) =>
            cell (margB P mb.2 0/2) (V 0 x0 mb.2) t mb.1) +
          condMutualInfo (fun x1 (mb : Fin 2 × Fin 2) x0 =>
            cell (p x0 x1 * margB P mb.2 1) (v 1 x0 x1 mb.2) t mb.1) := by
      unfold gicLHS
      simp only [hsumcell]
      simp only [hcell]
    have hbound := (calc
      (gicLHS P ε (channelA6 e f) - gicLHS P ε (channelA6 0 f)) * Real.log 2 =
        (mutualInfo (fun x0 (mb : Fin 2 × Fin 2) => cell (margB P mb.2 0/2) (V 0 x0 mb.2) e mb.1) -
          mutualInfo (fun x0 (mb : Fin 2 × Fin 2) => cell (margB P mb.2 0/2) (V 0 x0 mb.2) 0 mb.1)) * Real.log 2 +
        (condMutualInfo (fun x1 (mb : Fin 2 × Fin 2) x0 => cell (p x0 x1 * margB P mb.2 1) (v 1 x0 x1 mb.2) e mb.1) -
          condMutualInfo (fun x1 (mb : Fin 2 × Fin 2) x0 => cell (p x0 x1 * margB P mb.2 1) (v 1 x0 x1 mb.2) 0 mb.1)) * Real.log 2 := by
        rw [hML e, hML 0]
        ring)
    rw [mi_binary_change (fun (_ : Fin 2) (b : Fin 2) => margB P b 0 / 2) (V 0) e,
      cmi_binary_change (fun (x1 b x0 : Fin 2) => p x0 x1 * margB P b 1)
        (fun x1 b x0 => v 1 x0 x1 b) e] at hbound
    have hB0 (b : Fin 2) : (∑ _x0 : Fin 2, margB P b 0/2) = margB P b 0 := by
      rw [Fin.sum_univ_two]; ring
    have hB1 (b x0 : Fin 2) : (∑ x1, p x0 x1 * margB P b 1) = margB P b 1 / 2 := by
      rw [← Finset.sum_mul, input_sum_row]
      ring
    simp only [hB0, hB1, hz.1, sub_zero] at hbound
    rw [hbound]
    simp only [E, entropyCoefficient, ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))) (f := fun b x0 =>
      binaryLnMass (margB P b 1 / 2) (V 1 x0 b) e - binaryLnMass (margB P b 1 / 2) (V 1 x0 b) 0)]
    have hreorder (k : Fin 2 → Fin 2 → Fin 2 → ℝ) :
        (∑ x1, ∑ b, ∑ x0, k x0 x1 b) = ∑ x0, ∑ x1, ∑ b, k x0 x1 b := by
      rw [Finset.sum_comm (f := fun x0 x1 => ∑ b, k x0 x1 b)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreorder]
    simp only [T, V]
    ring
  have hright (e : ℝ) :
      2 * (gicRHS P ε (channelA6 e f) * Real.log 2) / e^2 =
        (∑ a, E (r a) (s a) e) - E 1 (∑ a, s a) e := by
    have hR (t : ℝ) : gicRHS P ε (channelA6 t f) =
        mutualInfo (fun a m => cell (r a) (s a) t m) := by
      unfold gicRHS
      congr
      funext a m
      simp [r,s,cell,channelA6,p]
      ring
    have hh := mi_bit_change r s e
    rw [← hR e, ← hR 0, hz.2, sub_zero, hsumr] at hh
    rw [hh]
    simp only [E, entropyCoefficient, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hLC (b x0 y : Fin 2) : Tendsto (E (margB P b y / 2) (V y x0 b)) (𝓝[>] 0)
      (𝓝 ((V y x0 b)^2/(margB P b y / 2))) :=
    entropyCoefficient_limit _ _ (by positivity [hBp b y]) (fun hzero => by
      have hp := hBp b y
      linarith)
  have hL0 : Tendsto (fun e => ∑ x0, ∑ b, E (margB P b 0 / 2) (V 0 x0 b) e)
      (𝓝[>] 0) (𝓝 (∑ x0, ∑ b, (V 0 x0 b)^2/(margB P b 0 / 2))) :=
    tendsto_finsetSum _ (fun x0 _ => tendsto_finsetSum _ (fun b _ => hLC b x0 0))
  have hLT : Tendsto (fun e => ∑ b, E (margB P b 0) (T b) e)
      (𝓝[>] 0) (𝓝 (∑ b, (T b)^2/margB P b 0)) :=
    tendsto_finsetSum _ (fun b _ => entropyCoefficient_limit _ _ (hBp b 0).le
      (fun hz => False.elim ((hBp b 0).ne' hz)))
  have hL1 : Tendsto (fun e => ∑ x0, ∑ b, E (margB P b 1 / 2) (V 1 x0 b) e)
      (𝓝[>] 0) (𝓝 (∑ x0, ∑ b, (V 1 x0 b)^2/(margB P b 1 / 2))) :=
    tendsto_finsetSum _ (fun x0 _ => tendsto_finsetSum _ (fun b _ => hLC b x0 1))
  have hLV : Tendsto (fun e => ∑ x0, ∑ x1, ∑ b, E (p x0 x1 * margB P b 1) (v 1 x0 x1 b) e)
      (𝓝[>] 0) (𝓝 (∑ x0, ∑ x1, ∑ b, (v 1 x0 x1 b)^2 / (p x0 x1 * margB P b 1))) := by
    refine tendsto_finsetSum _ fun x0 _ => tendsto_finsetSum _ fun x1 _ =>
      tendsto_finsetSum _ fun b _ => entropyCoefficient_limit _ _
        (mul_nonneg (hpn x0 x1) (hBp b 1).le) fun hzero => ?_
    exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp hzero).resolve_right (hBp b 1).ne'))
  have hRS : Tendsto (fun e => ∑ a, E (r a) (s a) e)
      (𝓝[>] 0) (𝓝 (∑ a, (s a)^2/r a)) :=
    tendsto_finsetSum _ (fun a _ => entropyCoefficient_limit _ _ (hrn a) (fun hz => by simp [s,hz]))
  have hRT := entropyCoefficient_limit 1 (∑ a, s a) (by norm_num) (by norm_num)
  have hleftlim := ((hL0.sub hLT).add hLV).sub hL1
  have hrightlim := hRS.sub hRT
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := le_of_tendsto_of_tendsto hleftlim hrightlim (by
    filter_upwards [hIC] with e he
    rw [← hleft, ← hright]
    gcongr)
  have hcond (x0 x1 : Fin 2) : p x0 x1 / (∑ x1', p x0 x1') = 2*p x0 x1 := by
    rw [input_sum_row]
    ring
  have hV (y x0 b : Fin 2) :
      1/2 * ((∑ x1, χ x0 x1 y b * (p x0 x1 / ∑ x1', p x0 x1'))^2 / margB P b y) =
        (V y x0 b)^2/(margB P b y/2) := by
    simp only [hcond, V, v, show ∀ x y : ℝ, x*(2*y) = 2*(y*x) by intros; ring,
      ← Finset.mul_sum]
    ring
  have hsign (F : Fin 2 → ℝ) : (∑ y, sgn y * F y) = F 0 - F 1 := by
    simp only [Fin.sum_univ_two, bit_sign_zero, bit_sign_one, one_mul, neg_one_mul, sub_eq_add_neg]
  have hmiddle :
      1/2 * ∑ x0, ∑ b, ∑ y, sgn y * (∑ x1, χ x0 x1 y b *
        (p x0 x1 / ∑ x1', p x0 x1'))^2 / margB P b y =
        (∑ x0, ∑ b, (V 0 x0 b)^2/(margB P b 0/2)) -
          (∑ x0, ∑ b, (V 1 x0 b)^2/(margB P b 1/2)) := by
    simp only [mul_div_assoc, hsign, Finset.mul_sum, mul_sub, hV, Finset.sum_sub_distrib]
  have hrs (x y : ℝ) : (x*y)^2/x = x*y^2 := by
    simpa using term_ratio x 1 y
  have hRterm (a : Fin 2 × Fin 2 × Fin 2) :
      (s a)^2 / r a = margA P a.2.2 (a.1+a.2.1) * p a.1 a.2.1 * f a.1 a.2.1 a.2.2^2 := by
    change (r a * f a.1 a.2.1 a.2.2)^2 / r a = _
    rw [hrs]
    dsimp [r]
    ring
  simp only [div_one, v, term_ratio, hRterm, Fintype.sum_prod_type] at hle
  simp only [← Finset.mul_sum] at hle
  change -(∑ b, (∑ x0, ∑ x1, χ x0 x1 0 b * p x0 x1)^2 / margB P b 0)
      + 1/2 * (∑ x0, ∑ b, ∑ y, sgn y * (∑ x1, χ x0 x1 y b *
        (p x0 x1 / ∑ x1', p x0 x1'))^2 / margB P b y)
      + (∑ x0, ∑ x1, p x0 x1 * ∑ b, χ x0 x1 1 b^2 / margB P b 1) ≤ _
  rw [hmiddle]
  have hT (b : Fin 2) :
      T b = ∑ x0, ∑ x1, χ x0 x1 0 b * p x0 x1 := by
    simp only [T,V,v, mul_comm (p _ _) (χ _ _ _ _)]
  simp_rw [← hT]
  have hS (x0 x1 a : Fin 2) : s (x0,x1,a) = f x0 x1 a * margA P a (x0+x1) * p x0 x1 := by
    simp only [s,r]; ring
  refine le_trans ?_ (le_trans hle ?_)
  · apply le_of_eq
    ring
  · apply le_of_eq
    simp only [hS, p]
    ring

end InfoCausalityTLM

