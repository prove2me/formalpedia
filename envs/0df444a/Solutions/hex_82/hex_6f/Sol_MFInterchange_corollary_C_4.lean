-- Prove2me | solution 1 for MFInterchange.corollary_C_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:35:47.559043+00:00
-- url     : https://prove2.me/submissions/0db1da3b-e5f1-4813-ba89-80c1b57b20e8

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

private theorem profile_sum {d n : ℕ} (hn : 0 < n) (a : Omega d n) : ∑ i, xOf a i = 1 := by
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

private theorem exponential_comparison {d n : ℕ} (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (a b : Omega d n) :
    Real.exp (-β * energy a) * Real.exp (n * entropy (xOf a)) ≤
      Real.exp (β * ((d : ℝ) - 1)) * Real.exp (n * (Fβ β (xOf a)-Fβ β (xOf b))) *
        (Real.exp (-β * energy b) * Real.exp (n * entropy (xOf b))) := by
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have ea := energy_entropy hn β a
  have eb := energy_entropy hn β b
  have h := mul_le_mul_of_nonneg_left (show bias b - bias a ≤ d-1 by
    linarith [(bias_bounds hn a).1,(bias_bounds hn b).2]) hβ.le
  linarith

end InterchangePort.FreeEnergy

open InterchangePort.FreeEnergy

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β)
    (lam η : Omega d n) :
    piβ β lam ≤ Real.exp (β * ((d : ℝ) - 1)) * ((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d * (d - 1)) *
      Real.exp (n * (Fβ β (xOf lam) - Fβ β (xOf η))) * piβ β η := by
  have nn : 0 < n := by omega
  let X : ℝ := ((n : ℝ)+1)^d
  let Y : ℝ := ((n : ℝ)+d)^(d.choose 2)
  let K : ℝ := Real.exp (β*((d : ℝ)-1))
  let E : ℝ := Real.exp (n * (Fβ β (xOf lam)-Fβ β (xOf η)))
  have xp : 0 < X := by dsimp [X]; positivity
  have yp : 0 < Y := by dsimp [Y]; positivity
  have hp : d*(d-1) = d.choose 2 + d.choose 2 := by
    have h := Nat.cast_choose_two (K := ℝ) d
    have dd : 1 ≤ d := by omega
    have : ((d*(d-1) : ℕ) : ℝ) = ((d.choose 2 + d.choose 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub dd]; linarith
    exact_mod_cast this
  have hw := exponential_comparison nn β hβ lam η
  have hu : (Pi lam).trace.re ≤ Y * Real.exp (n * entropy (xOf lam)) := (lemma_C_1 d n hd hn lam).2.2
  have hl : Real.exp (n * entropy (xOf η)) ≤ (Pi η).trace.re * (X*Y) :=
    (div_le_iff₀ (mul_pos xp yp)).1 (lemma_C_1 d n hd hn η).2.1
  rw [gibbs_weight_trace hd hn β lam, gibbs_weight_trace hd hn β η,hp,pow_add,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (partition_nonneg hd hn β lam)
  change _ ≤ K * X * (Y*Y) * E * _
  calc
    _ ≤ Real.exp (-β * energy lam) * (Y * Real.exp (n * entropy (xOf lam))) :=
        mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
    _ = Y * (Real.exp (-β * energy lam) * Real.exp (n * entropy (xOf lam))) := by ring
    _ ≤ Y * (K * E * (Real.exp (-β * energy η) * Real.exp (n * entropy (xOf η)))) :=
        mul_le_mul_of_nonneg_left hw yp.le
    _ ≤ Y * (K * E * (Real.exp (-β * energy η) * ((Pi η).trace.re*(X*Y)))) := by
        gcongr
    _ = _ := by ring
