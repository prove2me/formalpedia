-- Prove2me | solution 1 for MFInterchange.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:42:40.675521+00:00
-- url     : https://prove2.me/submissions/439b94dd-852c-46a5-8438-6147c3d9a90c

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_fa.hex_49.Thm_MFInterchange_lemma_C_1
import Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

open MFInterchange Matrix Finset
namespace InterchangePort.FreeEnergy
open scoped Matrix.Norms.Operator in
private theorem exp_eigen_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℂ) (c : ℂ) (h : A * P = c • P) :
    NormedSpace.exp A * P = Complex.exp c • P := by
  have hc : SemiconjBy P (algebraMap ℂ (Matrix ι ι ℂ) c) A := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, ← Complex.exp_eq_exp_ℂ] at he
  exact he

theorem exp_sector {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    NormedSpace.exp (-(β : ℂ) • Ham d n) * Pi a = (Real.exp (-β * energy a) : ℂ) • Pi a := by
  rw [Complex.ofReal_exp]
  apply exp_eigen_projector
  simp only [Matrix.smul_mul, lemma_C_2 d n hd hn a, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg]

private theorem weighted_trace {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    (Matrix.trace (NormedSpace.exp (-(β : ℂ) • Ham d n) * Pi a)).re =
      Real.exp (-β * energy a) * (Matrix.trace (Pi a)).re := by
  rw [exp_sector hd hn, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- The common normalizer is a sum of nonnegative unnormalized sector weights. -/
theorem partition_nonneg {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    0 ≤ Zβ d n β := by
  have hs := (KWSpectrum.Estimator.eq_2_4_projections a).2.2.2.2.1
  change (∑ b : Omega d n, Pi b) = 1 at hs
  unfold Zβ
  conv_rhs => arg 1; arg 1; rw [← Matrix.mul_one (NormedSpace.exp _), ← hs, Finset.mul_sum]
  rw [Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro b _
  rw [weighted_trace hd hn]
  apply mul_nonneg (Real.exp_pos _).le
  exact le_trans (by positivity) (lemma_C_1 d n hd hn b).2.1

/-- Gibbs mass in terms of the unnormalized sector trace. -/
theorem gibbs_weight_trace {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    piβ β a = (Real.exp (-β * energy a) * (Matrix.trace (Pi a)).re) / Zβ d n β := by
  simp only [piβ, rho, SysBathGibbs.gibbsPow, one_mul, Zβ, Real.rpow_neg_one, Matrix.smul_mul,
    exp_sector hd hn, smul_smul, Matrix.trace_smul, smul_eq_mul,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem profile_sum {d n : ℕ} (hn : 0 < n) (a : Omega d n) : ∑ i, xOf a i = 1 := by
  have h : a.val.card = ∑ i ∈ range d, a.val.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((a.val.colLen_anti 0 c.2 c.2.zero_le).trans a.property.2))
  rw [← Fin.sum_univ_eq_sum_range (fun i => a.val.rowLen i),a.property.1] at h
  have hs : (∑ i : Fin d, (rows a i : ℝ)) = n := by exact_mod_cast h.symm
  rw [show (∑ i, xOf a i) = (∑ i, (rows a i : ℝ))/n from (Finset.sum_div _ _ _).symm,hs,div_self]
  exact_mod_cast hn.ne'

/-- The linear correction to the quadratic extensive energy. -/
private noncomputable def bias {d n : ℕ} (a : Omega d n) : ℝ := ∑ i : Fin d, (i.val : ℝ) * xOf a i

private theorem bias_bounds {d n : ℕ} (hn : 0 < n) (a : Omega d n) : 0 ≤ bias a ∧ bias a ≤ d-1 := by
  have hx (i : Fin d) : 0 ≤ xOf a i := by unfold xOf; positivity
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i)
  · calc _ ≤ ∑ i : Fin d, ((d : ℝ)-1) * xOf a i := by
           apply sum_le_sum; intro i _
           apply mul_le_mul_of_nonneg_right _ (hx i)
           have h : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
           linarith
         _ = _ := by rw [←Finset.mul_sum, profile_sum hn, mul_one]

theorem energy_entropy {d n : ℕ} (hn : 0 < n) (β : ℝ) (a : Omega d n) :
    -β * energy a + n * entropy (xOf a) = n * Fβ β (xOf a) - β * (bias a + 1/2) := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr (i : Fin d) : (rows a i : ℝ) = (n : ℝ) * xOf a i := by unfold xOf; field_simp
  have hsq : (∑ i : Fin d, (rows a i : ℝ)^2) = (n : ℝ)^2 * ∑ i, (xOf a i)^2 := by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [hr]; ring
  have hlin : (∑ i : Fin d, (2*(i.val : ℝ)+1)*(rows a i : ℝ)) = (n : ℝ)*(2*bias a+1) := by
    calc
      _ = (n : ℝ) * (2*bias a + ∑ i, xOf a i) := by
        rw [bias, Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
        apply sum_congr rfl; intro i _; rw [hr]; ring
      _ = _ := by rw [profile_sum hn]
  rw [MFInterchange.energy,Fβ,hsq,hlin]
  field_simp
  <;> ring

end InterchangePort.FreeEnergy

open MFInterchange Finset
namespace InterchangePort

/-- Count all boxes by their row fibers. -/
theorem sum_young_rows {d n : ℕ} (lam : Omega d n) : ∑ i, rows lam i = n := by
  have h : lam.val.card = ∑ i ∈ range d, lam.val.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((lam.val.colLen_anti 0 c.2 c.2.zero_le).trans lam.property.2))
  rw [← Fin.sum_univ_eq_sum_range lam.val.rowLen] at h
  exact h.symm.trans lam.property.1

theorem profile_entropy {d n : ℕ} (hn : 0 < n) (lam : Omega d n) :
    (n : ℝ) * entropy (xOf lam) =
      ∑ i, (rows lam i : ℝ) * Real.log ((n : ℝ) / rows lam i) := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [entropy,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : rows lam i = 0
  · simp [xOf,h,Real.negMulLog]
  · have h' : (rows lam i : ℝ) ≠ 0 := by exact_mod_cast h
    rw [xOf,Real.negMulLog,Real.log_div h' nn,Real.log_div nn h']
    field_simp
    ring

end InterchangePort

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
open _root_.Nat hiding log
open Stirling
open scoped Nat
namespace Real
theorem log_factorial_le (n : ℕ) : log n ! ≤ n * log n - n + log n / 2 + 1 := by
  obtain _ | m := n
  · simp
  have hlog := log_le_log (stirlingSeq'_pos m) (stirlingSeq'_antitone (Nat.zero_le m))
  simp (disch := positivity) only [Function.comp_apply, log_stirlingSeq_formula,
    log_mul, log_div, log_exp, factorial_one, cast_one, log_one] at hlog
  linarith

end Real

/-! The upper log-factorial bound is the Tau Ceti contributors’ `Real.log_factorial_le`,
from TauCeti.Analysis.SpecialFunctions.Log.Factorial, licensed under Apache-2.0. -/

namespace PaperLib.Multinomial
open Finset Real
/-- The logarithmic main term, extended to a count of zero using `Real.log 0 = 0`. -/
noncomputable def factorialMain (m : ℕ) : ℝ := (m : ℝ)*log m-m+log m/2

private theorem log_factorial_bounds (m : ℕ) :
    factorialMain m ≤ log m.factorial ∧ log m.factorial ≤ factorialMain m + 1 := by
  refine ⟨?_,?_⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [factorialMain]
    · have hpi : 0 ≤ log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      unfold factorialMain
      linarith [Stirling.le_log_factorial_stirling hm]
  · exact Real.log_factorial_le m

/-- Uniform factorial-ratio bounds with constants independent of the cell counts. -/
theorem factorial_ratio_log {d : ℕ} (n : ℕ) (row : Fin d → ℕ) :
    factorialMain n - (∑ i, factorialMain (row i)) - d ≤
        log ((n.factorial : ℝ)/∏ i, ((row i).factorial : ℝ)) ∧
    log ((n.factorial : ℝ)/∏ i, ((row i).factorial : ℝ)) ≤
        factorialMain n - (∑ i, factorialMain (row i)) + 1 := by
  have hp : 0 < ∏ i, ((row i).factorial : ℝ) := prod_pos fun _ _ => by positivity
  rw [log_div (by positivity) hp.ne', Real.log_prod (fun i _ => by positivity)]
  have hl := sum_le_sum (s := univ) (fun (i : Fin d) _ => (log_factorial_bounds (row i)).1)
  have hu := sum_le_sum (s := univ) (fun (i : Fin d) _ => (log_factorial_bounds (row i)).2)
  simp only [sum_add_distrib, sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  constructor <;> linarith [(log_factorial_bounds n).1,(log_factorial_bounds n).2]

end PaperLib.Multinomial


open MFInterchange Finset Real PaperLib.Multinomial
namespace InterchangePort.Sharp

private theorem active_card {d n : ℕ} (a : Omega d n) :
    (univ.filter (fun i : Fin d => rows a i ≠ 0)).card = numRows a := by
  have hm (i : Fin d) : rows a i ≠ 0 ↔ i.val < numRows a := by
    change a.val.rowLen i.val ≠ 0 ↔ i.val < a.val.colLen 0
    rw [←YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega
  let f : Fin (numRows a) ↪ Fin d := Fin.castLEEmb a.property.2
  have h : univ.filter (fun i : Fin d => rows a i ≠ 0) = univ.map f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,Finset.mem_map]
    rw [hm]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩; exact j.isLt
  rw [h,card_map,Finset.card_univ,Fintype.card_fin]

private noncomputable def prefactor {d n : ℕ} (a : Omega d n) :=
  (n : ℝ) ^ (-((numRows a : ℝ)-1)/2) *
    ∏ i ∈ univ.filter (fun i : Fin d => rows a i ≠ 0), xOf a i ^ (-(1/2 : ℝ))

private theorem prefactor_pos {d n : ℕ} (hn : 0 < n) (a : Omega d n) : 0 < prefactor a := by
  apply mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  apply Finset.prod_pos; intro i hi
  exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_filter.mp hi).2)) (by exact_mod_cast hn)) _

private theorem log_prefactor {d n : ℕ} (hn : 0 < n) (a : Omega d n) :
  log (prefactor a) = (log n - ∑ i, log (rows a i))/2 := by
  let s := univ.filter (fun i : Fin d => rows a i ≠ 0)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx (i) (hi : i ∈ s) : 0 < xOf a i :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_filter.mp hi).2)) hnr
  have hl : (∑ i ∈ s, Real.log (rows a i)) = ∑ i, Real.log (rows a i) := by
    apply sum_subset (filter_subset _ _)
    intro i _ hi
    have h : rows a i = 0 := by simpa [s] using hi
    simp [h]
  have he (i) (hi : i ∈ s) : log (xOf a i ^ (-(1/2 : ℝ))) =
      -(1/2 : ℝ) * (log (rows a i)-log n) := by
    rw [Real.log_rpow (hx i hi),xOf,Real.log_div (by exact_mod_cast (mem_filter.mp hi).2) hnr.ne']
  change log (_ * ∏ i ∈ s, _) = _
  rw [Real.log_mul (Real.rpow_pos_of_pos hnr _).ne' (prod_pos (fun i hi => Real.rpow_pos_of_pos (hx i hi) _)).ne',
    Real.log_rpow hnr,Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hx i hi) _).ne'),sum_congr rfl he,
    ←mul_sum,sum_sub_distrib,hl,sum_const,nsmul_eq_mul]
  change _ + _ * (_ - ((univ.filter _).card : ℝ)*_) = _
  rw [active_card a]
  ring

private theorem profile_main {d n : ℕ} (hn : 0 < n) (a : Omega d n) :
    factorialMain n - (∑ i, factorialMain (rows a i)) = log (prefactor a) + n * entropy (xOf a) := by
  have hr : (∑ i : Fin d, (rows a i : ℝ)) = n := by exact_mod_cast InterchangePort.sum_young_rows a
  have e (i : Fin d) : (rows a i : ℝ)*log ((n : ℝ)/rows a i) =
      (rows a i : ℝ)*log n-(rows a i : ℝ)*log (rows a i) := by
    by_cases hi : rows a i = 0
    · simp [hi]
    · rw [Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hi), mul_sub]
  rw [log_prefactor hn,InterchangePort.profile_entropy hn a, sum_congr rfl (fun i _ => e i),sum_sub_distrib,←sum_mul,hr]
  unfold factorialMain
  simp only [sum_add_distrib,sum_sub_distrib,←Finset.sum_div,hr]
  ring

private theorem factorial_approx {d n : ℕ} (hn : 0 < n) (a : Omega d n) :
    exp (-(d : ℝ))*(prefactor a * exp (n*entropy (xOf a))) ≤
      (n.factorial : ℝ) / ∏ i, ((rows a i).factorial : ℝ) ∧
    (n.factorial : ℝ) / (∏ i, ((rows a i).factorial : ℝ)) ≤
      exp 1*(prefactor a * exp (n*entropy (xOf a))) := by
  obtain ⟨hl,hu⟩ := factorial_ratio_log n (rows a)
  rw [profile_main hn a] at hl hu
  have hp := prefactor_pos hn a
  have hf : 0 < (n.factorial : ℝ) / ∏ i, ((rows a i).factorial : ℝ) :=
    div_pos (by positivity) (prod_pos fun _ _ => by positivity)
  constructor <;> apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    rw [log_mul (Real.exp_pos _).ne' (mul_pos hp (Real.exp_pos _)).ne',log_exp,
        log_mul hp.ne' (Real.exp_pos _).ne',log_exp] <;> linarith

private theorem weighted_entropy {d n : ℕ} (hn : 0 < n) (β : ℝ) (a : Omega d n) :
    exp (-β*energy a) * exp (n*entropy (xOf a)) =
      exp (-(β/2)*∑ i : Fin d, (2*(i.val : ℝ)+1)*xOf a i) * exp (n*Fβ β (xOf a)) := by
  have h := InterchangePort.FreeEnergy.energy_entropy hn β a
  change _ = _ - β*((∑ i : Fin d, (i.val : ℝ)*xOf a i)+1/2) at h
  have e : (∑ i : Fin d, (2*(i.val : ℝ)+1)*xOf a i) =
    2*(∑ i : Fin d, (i.val : ℝ)*xOf a i)+1 := by
    simp_rw [add_mul,one_mul,mul_assoc];rw [sum_add_distrib,←Finset.mul_sum,InterchangePort.FreeEnergy.profile_sum hn a]
  rw [←Real.exp_add,←Real.exp_add,e]
  congr 1
  linarith

theorem lemma_C3 (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ β : ℝ, 0 < β → ∀ lam : Omega d n,
      c * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) ≤ piβ β lam ∧
      piβ β lam ≤
        C * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) := by
  refine ⟨exp (-(d : ℝ)),exp 1,Real.exp_pos _,Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]),?_⟩
  intro n hn β hβ a
  have nn : 0 < n := by omega
  let M : ℝ := (n.factorial : ℝ) / ∏ i, ((rows a i).factorial : ℝ)
  obtain ⟨he,hl,_⟩ := lemma_C_1 d n hd hn a
  have ht := congrArg Complex.re he
  change (Pi a).trace.re = M*p1p2 a at ht
  have hm : 0 < M := div_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
  have htrace : 0 ≤ (Pi a).trace.re := le_trans (by positivity) hl
  rw [ht] at htrace
  have hp : 0 ≤ p1p2 a := nonneg_of_mul_nonneg_right htrace hm
  let A : ℝ := exp (-β*energy a) * p1p2 a / Zβ d n β
  have ha : 0 ≤ A := div_nonneg (mul_nonneg (Real.exp_pos _).le hp)
    (InterchangePort.FreeEnergy.partition_nonneg hd hn β a)
  have hw : piβ β a = A*M := by rw [InterchangePort.FreeEnergy.gibbs_weight_trace hd hn, ht]; dsimp [A];ring
  have hf : A*(prefactor a*exp (n*entropy (xOf a))) =
      (1/Zβ d n β) * prefactor a * exp (-(β/2)*∑ i : Fin d, (2*(i.val : ℝ)+1)*xOf a i) * p1p2 a * exp (n*Fβ β (xOf a)) := by
    dsimp [A]; rw [show exp (-β*energy a)*p1p2 a/Zβ d n β*(prefactor a*exp (n*entropy (xOf a))) =
      (1/Zβ d n β)*prefactor a*(exp (-β*energy a)*exp (n*entropy (xOf a)))*p1p2 a by ring,weighted_entropy nn];ring
  obtain ⟨hl',hu'⟩ := factorial_approx nn a
  rw [hw]
  have hs (z : ℝ) : z*((1/Zβ d n β)*(n : ℝ)^(-((numRows a : ℝ)-1)/2)*
      (∏ i ∈ univ.filter (fun i : Fin d => rows a i ≠ 0),xOf a i ^ (-(1/2 : ℝ))) *
      exp (-(β/2)*∑ i : Fin d, (2*(i.val : ℝ)+1)*xOf a i) * p1p2 a * exp (n*Fβ β (xOf a))) =
      A*(z*(prefactor a*exp (n*entropy (xOf a)))) := by
    rw [mul_left_comm A z,hf];unfold prefactor;ring
  rw [hs,hs]
  exact ⟨mul_le_mul_of_nonneg_left hl' ha,mul_le_mul_of_nonneg_left hu' ha⟩

end InterchangePort.Sharp

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ β : ℝ, 0 < β → ∀ lam : Omega d n,
      c * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) ≤ piβ β lam ∧
      piβ β lam ≤
        C * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) := InterchangePort.Sharp.lemma_C3 d hd

