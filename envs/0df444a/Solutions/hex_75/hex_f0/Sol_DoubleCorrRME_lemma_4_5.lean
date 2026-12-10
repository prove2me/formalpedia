-- Prove2me | solution 1 for DoubleCorrRME.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T23:01:08.062776+00:00
-- url     : https://prove2.me/submissions/c7e2f75a-63e4-4704-a146-23019234a8bf

import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Definitions.hex_83.hex_52.Def_DoubleCorrRME_Model
import Definitions.hex_b2.hex_a7.Def_DoubleCorrRME_Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustPermAverage {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ * ∑ p, f p

theorem cg_robust_perm_precomposition {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) (a : Equiv.Perm X) :
    cgRobustPermAverage (fun p => f (a.trans p)) = cgRobustPermAverage f := by
  let e : Equiv.Perm X ≃ Equiv.Perm X :=
    ⟨fun p => a.trans p,fun p => a.symm.trans p,
      fun p => by ext x; simp, fun p => by ext x; simp⟩
  unfold cgRobustPermAverage
  rw [← e.sum_comp f]
  rfl

theorem cg_robust_perm_one_pos {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (i j : X) :
    cgRobustPermAverage (fun p => f (p i)) = cgRobustPermAverage (fun p => f (p j)) := by
  simpa [Equiv.trans_apply] using
    (cg_robust_perm_precomposition (fun p => f (p i)) (Equiv.swap i j)).symm

theorem cg_robust_perm_pair_transport {X : Type*} [DecidableEq X]
    (i j k l : X) (ij : i ≠ j) (kl : k ≠ l) :
    ∃ a : Equiv.Perm X, a i=k ∧ a j=l := by
  let A := Equiv.swap i k
  let B := Equiv.swap (A j) l
  have K : A i=k := by simp [A]
  have N : k ≠ A j := fun h => ij (A.injective (K.trans h))
  refine ⟨A.trans B,?_ ,?_⟩
  · simp [Equiv.trans_apply,K,B,Equiv.swap_apply_of_ne_of_ne N kl]
  · simp [Equiv.trans_apply,B]

theorem cg_robust_perm_two_pos {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → X → ℝ) (i j k l : X) (ij : i ≠ j) (kl : k ≠ l) :
    cgRobustPermAverage (fun p => f (p i) (p j)) =
      cgRobustPermAverage (fun p => f (p k) (p l)) := by
  obtain ⟨a,A,B⟩ := cg_robust_perm_pair_transport i j k l ij kl
  simpa [Equiv.trans_apply,A,B] using
    (cg_robust_perm_precomposition (fun p => f (p i) (p j)) a).symm

/-- Single-coordinate marginals of a uniformly random permutation are
uniform, including when its observations are not independent. -/
theorem cg_robust_perm_uniform_one {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (i : X) :
    cgRobustPermAverage (fun p => f (p i)) = (Fintype.card X : ℝ)⁻¹ * ∑ j,f j := by
  have P : (0:ℝ) < Fintype.card X := by
    letI : Nonempty X := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have Q : (0:ℝ) < Fintype.card (Equiv.Perm X) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩)
  have K : (∑ j : X, cgRobustPermAverage (fun p => f (p j))) = ∑ j,f j := by
    unfold cgRobustPermAverage
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Equiv.sum_comp]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ Q.ne',one_mul]
  simp_rw [cg_robust_perm_one_pos f _ i] at K
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at K
  rw [← K,← mul_assoc,inv_mul_cancel₀ P.ne',one_mul]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_uniform_pair {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → X → ℝ) (i j : X) (ij : i ≠ j) :
    cgRobustPermAverage (fun p => f (p i) (p j)) =
      (((Finset.univ : Finset X).offDiag).card : ℝ)⁻¹ *
        ∑ x ∈ (Finset.univ : Finset X).offDiag, f x.1 x.2 := by
  classical
  let O := (Finset.univ : Finset X).offDiag
  have OM : ∀ x : X×X, x ∈ O ↔ x.1 ≠ x.2 := by intro x; simp [O,Finset.mem_offDiag]
  have ON : O.Nonempty := ⟨(i,j),(OM _).mpr ij⟩
  have P : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr ON
  have Q : (0:ℝ) < Fintype.card (Equiv.Perm X) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩)
  have rearrange (p : Equiv.Perm X) :
      ∑ x ∈ O, f (p x.1) (p x.2) = ∑ x ∈ O, f x.1 x.2 := by
    apply Finset.sum_bij (fun x _ => (p x.1,p x.2))
    · intro x hx
      exact (OM _).mpr (fun e => (OM _).mp hx (p.injective e))
    · intro a _ b _ E
      exact Prod.ext (p.injective (congrArg Prod.fst E)) (p.injective (congrArg Prod.snd E))
    · intro b hb
      exact ⟨(p.symm b.1,p.symm b.2),(OM _).mpr (fun e => (OM _).mp hb (p.symm.injective e)),
        by simp⟩
    · simp
  have K : (∑ x ∈ O,cgRobustPermAverage (fun p => f (p x.1) (p x.2))) = ∑ x ∈ O,f x.1 x.2 := by
    unfold cgRobustPermAverage
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [rearrange]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ Q.ne',one_mul]
  have H : (∑ x ∈ O,cgRobustPermAverage (fun p => f (p x.1) (p x.2))) =
      ∑ x ∈ O,cgRobustPermAverage (fun p => f (p i) (p j)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact cg_robust_perm_two_pos f _ _ _ _ ((OM _).mp hx) ij
  rw [H,Finset.sum_const,nsmul_eq_mul] at K
  change _ = (O.card : ℝ)⁻¹ * _
  rw [← K,← mul_assoc,inv_mul_cancel₀ P.ne',one_mul]

/-- Separate the ordered cross terms in the square of a finite sum. -/
theorem cg_robust_sum_sq_offdiag {X : Type*} [DecidableEq X]
    (F : Finset X) (v : X→ℝ) :
    (∑ i ∈ F, v i)^2 = (∑ i ∈ F, (v i)^2) + ∑ p ∈ F.offDiag, v p.1*v p.2 := by
  have E : (∑ i ∈ F, v i)^2 = ∑ p ∈ F ×ˢ F, v p.1*v p.2 := by
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    simp only [Finset.mul_sum]
  rw [E,← Finset.diag_union_offDiag,Finset.sum_union (Finset.disjoint_diag_offDiag F)]
  congr 1
  unfold Finset.diag
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_avg_add {X : Type*} [Fintype X] [DecidableEq X]
    (f g : Equiv.Perm X → ℝ) :
    cgRobustPermAverage (fun p => f p + g p) =
      cgRobustPermAverage f + cgRobustPermAverage g := by
  simp [cgRobustPermAverage,Finset.sum_add_distrib,mul_add]

theorem cg_robust_perm_avg_sum {X I : Type*} [Fintype X] [DecidableEq X]
    (F : Finset I) (f : Equiv.Perm X → I → ℝ) :
    cgRobustPermAverage (fun p => ∑ i ∈ F,f p i) = ∑ i ∈ F,cgRobustPermAverage (fun p => f p i) := by
  unfold cgRobustPermAverage
  rw [← Finset.mul_sum,Finset.sum_comm]

theorem cg_robust_perm_cross_negative {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (zero : ∑ i,x i = 0) (i j : X) (ij : i ≠ j) :
    cgRobustPermAverage (fun p => x (p i)*x (p j)) ≤ 0 := by
  rw [cg_robust_perm_uniform_pair (fun a b => x a*x b) i j ij]
  have H := cg_robust_sum_sq_offdiag (Finset.univ : Finset X) x
  rw [zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at H
  have P : 0 ≤ ∑ j,x j^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith

/-- A fixed-size group of permuted entries is sampled without replacement.
Its centered sum has no larger second moment than the same number of
independent draws with replacement. -/
theorem cg_robust_perm_group_sq_le {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (zero : ∑ i,x i = 0) (R : Finset X) :
    cgRobustPermAverage (fun p => (∑ i ∈ R,x (p i))^2) ≤
      (R.card : ℝ) * ((Fintype.card X : ℝ)⁻¹ * ∑ i,x i^2) := by
  simp_rw [cg_robust_sum_sq_offdiag]
  rw [cg_robust_perm_avg_add,cg_robust_perm_avg_sum,cg_robust_perm_avg_sum]
  simp_rw [cg_robust_perm_uniform_one (fun j => x j^2)]
  rw [Finset.sum_const,nsmul_eq_mul]
  have B : (∑ i ∈ R.offDiag, cgRobustPermAverage (fun p => x (p i.1)*x (p i.2))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact cg_robust_perm_cross_negative x zero i.1 i.2 (Finset.mem_offDiag.mp hi).2.2
  linarith

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_avg_mono {X : Type*} [Fintype X] [DecidableEq X]
    (f g : Equiv.Perm X → ℝ) (H : ∀ p,f p≤g p) :
    cgRobustPermAverage f ≤ cgRobustPermAverage g := by
  unfold cgRobustPermAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => H p)) (by positivity)

theorem cg_robust_perm_avg_const_mul {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) (r : ℝ) :
    cgRobustPermAverage (fun p => r*f p) = r*cgRobustPermAverage f := by
  simp [cgRobustPermAverage,← Finset.mul_sum,mul_left_comm]

theorem cg_robust_batch_projection_second {N n d : ℕ} (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1 / ((N:ℝ)*n)) * ∑ k,(inner ℝ h (v k))^2 ≤ ‖h‖^2)
    (i : Fin N) :
    permAvg (N*n) (fun p => (inner ℝ h (batchMean v p i))^2) ≤  ‖h‖^2 / (n:ℝ) := by
  let e : Fin n ↪ Fin (N*n) := ⟨fun j => finProdFinEquiv (i,j),by
    intro a b E; exact congrArg Prod.snd (finProdFinEquiv.injective E)⟩
  let F : Finset (Fin (N*n)) := Finset.univ.map e
  let x (k : Fin (N*n)) := inner ℝ h (v k)
  have xc : ∑ k,x k=0 := by
    change ∑ k,inner ℝ h (v k)=0
    rw [← inner_sum,center,inner_zero_right]
  have En (p : Equiv.Perm (Fin (N*n))) :
      inner ℝ h (batchMean v p i) = (n:ℝ)⁻¹*(∑ k ∈ F,x (p k)) := by
    unfold batchMean
    rw [real_inner_smul_right,inner_sum]
    rw [show F = Finset.univ.map e from rfl,Finset.sum_map] <;> rfl
  have Ec : F.card=n := by simp [F,Finset.card_map,Fintype.card_fin]
  have B := (cg_robust_perm_group_sq_le x xc F)
  have eq : (permAvg (N*n) (fun p => (inner ℝ h (batchMean v p i))^2)) =
      (n:ℝ)⁻¹^2 * cgRobustPermAverage (fun p => (∑ k ∈ F,x (p k))^2) := by
    simp_rw [En,mul_pow]
    change cgRobustPermAverage _ = _
    rw [cg_robust_perm_avg_const_mul]
  rw [eq]
  calc
    _ ≤ (n:ℝ)⁻¹^2 * ((n:ℝ)*((Fintype.card (Fin (N*n)) : ℝ)⁻¹*(∑ k,x k^2))) :=
      mul_le_mul_of_nonneg_left (by simpa only [Ec] using B) (sq_nonneg _)
    _ = (n:ℝ)⁻¹ * ((1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2)) := by
      simp only [Fintype.card_fin,Nat.cast_mul, one_div,x]
      have positive : (0:ℝ)<n := by exact_mod_cast np
      field_simp [positive.ne'] <;> ring
    _ ≤ (n:ℝ)⁻¹ * ‖h‖^2 :=
      mul_le_mul_of_nonneg_left cov (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [div_eq_inv_mul]

theorem cg_robust_batch_G_second {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permAvg (N*n) (fun p => (gH v h p)^2) ≤ ‖h‖^2 / (n:ℝ) := by
  have P : (0:ℝ)<N := by exact_mod_cast Np
  let f (p : Equiv.Perm (Fin (N*n))) (i : Fin N) := inner ℝ h (batchMean v p i)
  have point (p : Equiv.Perm (Fin (N*n))) :
      (gH v h p)^2 ≤ (N:ℝ)⁻¹*(∑ i,f p i^2) := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i => |f p i|) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at H
    unfold gH
    change ((N:ℝ)⁻¹*(∑ i,|f p i|))^2 ≤ _
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg ((N:ℝ)⁻¹))).trans_eq
    field_simp [P.ne'] <;> ring
  change cgRobustPermAverage _ ≤ _
  apply (cg_robust_perm_avg_mono _ _ point).trans
  rw [cg_robust_perm_avg_const_mul,cg_robust_perm_avg_sum]
  calc
    _ ≤ (N:ℝ)⁻¹ * (∑ _ : Fin N, ‖h‖^2/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
        cg_robust_batch_projection_second np v h center cov i)) (by positivity)
    _ = _ := by simp [nsmul_eq_mul,Fintype.card_fin,← mul_assoc,inv_mul_cancel₀ P.ne']

/-- The p = 2 case of the registered fixed-direction concentration claim,
with the leading constant one and no need for its extra sqrt(2/(N n)) term. -/
theorem cg_robust_batch_G_L2 {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permLp (N*n) 2 (gH v h) ≤ ‖h‖ / Real.sqrt n := by
  unfold permLp
  simp_rw [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow]
  have H := Real.sqrt_le_sqrt (cg_robust_batch_G_second Np np v h center cov)
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg h)] at H
  exact H

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_batch_L1_sensitivity {N n d : ℕ}
    (v : Fin (N*n) → DoubleCorrRME.Vec d) (h : DoubleCorrRME.Vec d)
    (p q : Equiv.Perm (Fin (N*n))) :
    |gH v h p - gH v h q| ≤ (((N:ℝ)*n)⁻¹) *
      ∑ k, |inner ℝ h (v (p k)) - inner ℝ h (v (q k))| := by
  let x k := inner ℝ h (v k)
  let a (i : Fin N) (j : Fin n) := finProdFinEquiv (i,j)
  have f (i : Fin N) (π : Equiv.Perm (Fin (N*n))) :
      inner ℝ h (batchMean v π i) = (n:ℝ)⁻¹ * ∑ j,x (π (a i j)) := by
    unfold batchMean
    rw [real_inner_smul_right,inner_sum]
  have B (i : Fin N) :
      abs (|inner ℝ h (batchMean v p i)| - |inner ℝ h (batchMean v q i)|) ≤
        (n:ℝ)⁻¹ * ∑ j, |x (p (a i j))-x (q (a i j))| := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [f,f,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  unfold gH
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have H : abs (∑ i : Fin N, (|inner ℝ h (batchMean v p i)| - |inner ℝ h (batchMean v q i)|)) ≤
      ∑ i : Fin N, (n:ℝ)⁻¹ * ∑ j, |x (p (a i j))-x (q (a i j))| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => B i))
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
  rw [← Finset.mul_sum,← Finset.sum_product']
  change (N:ℝ)⁻¹ * ((n:ℝ)⁻¹*∑ z : Fin N×Fin n,
        |x (p (finProdFinEquiv z))-x (q (finProdFinEquiv z))|) = _
  rw [show (∑ z : Fin N×Fin n,|x (p (finProdFinEquiv z))-x (q (finProdFinEquiv z))|) =
      ∑ k,|x (p k)-x (q k)| from finProdFinEquiv.sum_comp (fun k => |x (p k)-x (q k)|)]
  rw [mul_inv]
  ring

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_swap_L1 {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (i j : X) :
    (∑ k,|x k-x (Equiv.swap i j k)|) = 2*|x i-x j| := by
  by_cases E : i=j
  · subst j
    simp
  let f (k : X) := |x k-x (Equiv.swap i j k)|
  have Z (k : X) (hi : k≠i) (hj : k≠j) : f k=0 := by
    simp [f,Equiv.swap_apply_of_ne_of_ne hi hj]
  have first := Finset.sum_erase_add (Finset.univ : Finset X) f (Finset.mem_univ i)
  have last := Finset.sum_erase_add ((Finset.univ : Finset X).erase i) f
    (Finset.mem_erase.mpr ⟨Ne.symm E,Finset.mem_univ j⟩)
  have rest : (∑ k ∈ ((Finset.univ : Finset X).erase i).erase j,f k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact Z k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  change (∑ k,f k)=_
  rw [← first,← last,rest,zero_add]
  simp [f,abs_sub_comm (x j) (x i),two_mul]

theorem cg_robust_batch_swap_bound {N n d : ℕ}
    (v : Fin (N*n) → Vec d) (h : Vec d) (p : Equiv.Perm (Fin (N*n))) (i j : Fin (N*n)) :
    |gH v h p - gH v h ((Equiv.swap i j).trans p)| ≤
      (((N:ℝ)*n)⁻¹) * (2*|inner ℝ h (v (p i))-inner ℝ h (v (p j))|) := by
  have H := cg_robust_batch_L1_sensitivity v h p ((Equiv.swap i j).trans p)
  simpa only [Equiv.trans_apply,cg_robust_swap_L1 (fun k => inner ℝ h (v (p k))) i j] using H

theorem cg_robust_sq_differences {X : Type*} [Fintype X] (x : X → ℝ) :
    (∑ i,∑ j,(x i-x j)^2) =
      2*(Fintype.card X:ℝ)*(∑ i,x i^2)-2*(∑ i,x i)^2 := by
  have E (i j : X) : (x i-x j)^2=x i^2+x j^2-2*x i*x j := by ring
  simp_rw [E,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,← Finset.mul_sum,← Finset.sum_mul]
  rw [← Finset.mul_sum (s:=Finset.univ) (f:=x) (a:=(2:ℝ))]
  ring

set_option maxHeartbeats 1300000 in
/-- Uniform deterministic energy bound for the batch statistic, summing over
all ordered transpositions. Diagonal transpositions contribute zero. -/
theorem cg_robust_batch_swap_gradient {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2)
    (p : Equiv.Perm (Fin (N*n))) :
    (∑ i,∑ j,(gH v h p - gH v h ((Equiv.swap i j).trans p))^2) ≤ 8*‖h‖^2 := by
  let x k := inner ℝ h (v (p k))
  let m := (N:ℝ)*n
  have mp : 0 < m := mul_pos (by exact_mod_cast Np) (by exact_mod_cast np)
  have M : (Fintype.card (Fin (N*n)) : ℝ) = m := by simp [m]
  have C : (∑ k,x k^2) ≤ m*‖h‖^2 := by
    have H := cov
    change 1/m * (∑ k,(inner ℝ h (v k))^2) ≤ _ at H
    rw [one_div, ← div_eq_inv_mul] at H
    exact (Equiv.sum_comp p (fun k => (inner ℝ h (v k))^2)).trans_le
      (by simpa [mul_comm] using (div_le_iff₀ mp).mp H)
  have sq (i j : Fin (N*n)) :
      (gH v h p-gH v h ((Equiv.swap i j).trans p))^2 ≤
        (4*m⁻¹^2)*(x i-x j)^2 := by
    have H := cg_robust_batch_swap_bound v h p i j
    change |gH v h p-gH v h ((Equiv.swap i j).trans p)| ≤ m⁻¹ * (2*|x i-x j|) at H
    have E := pow_le_pow_left₀ (abs_nonneg _) H 2
    simpa only [mul_pow,sq_abs, show (2:ℝ)^2=4 by norm_num,mul_left_comm,mul_comm,mul_assoc] using E
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => sq i j))).trans
  simp_rw [← Finset.mul_sum]
  rw [cg_robust_sq_differences,M]
  have B : 2*m*(∑ i,x i^2)-2*(∑ i,x i)^2 ≤ 2*m*(m*‖h‖^2) := by
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left C (by positivity))
  apply (mul_le_mul_of_nonneg_left B (by positivity)).trans_eq
  field_simp [mp.ne'] <;> ring

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Finite log-sum inequality for positive masses. -/
theorem cg_robust_log_sum {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * Real.log (a i / b i) := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  have P : 0 < A := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have Q : 0 < B := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have one (i : I) : a i * (Real.log (A/B) - Real.log (a i/b i)) ≤ (A/B)*b i-a i := by
    have X : 0 < (A/B)/(a i/b i) := div_pos (div_pos P Q) (div_pos (ha i) (hb i))
    have L := Real.log_le_sub_one_of_pos X
    rw [Real.log_div (div_ne_zero P.ne' Q.ne') (div_ne_zero (ha i).ne' (hb i).ne')] at L
    have J := mul_le_mul_of_nonneg_left L (ha i).le
    refine J.trans_eq ?_
    field_simp [P.ne',Q.ne',(ha i).ne',(hb i).ne'] <;> ring
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at S
  change A * Real.log (A/B) - (∑ i,a i * Real.log (a i/b i)) ≤ A/B*B-A at S
  rw [div_mul_cancel₀ _ Q.ne',sub_self] at S
  exact sub_nonpos.mp S

noncomputable def cgRobustEntropyPair (a b : ℝ) :=
  (a-b)*(Real.log a-Real.log b)

theorem cg_robust_entropy_pair_log_sum {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    cgRobustEntropyPair (∑ i,a i) (∑ i,b i) ≤ ∑ i,cgRobustEntropyPair (a i) (b i) := by
  have P : 0 < ∑ i,a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have Q : 0 < ∑ i,b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have E (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      cgRobustEntropyPair a b = a*Real.log (a/b) + b*Real.log (b/a) := by
    rw [cgRobustEntropyPair,Real.log_div ha.ne' hb.ne',Real.log_div hb.ne' ha.ne']
    ring
  rw [E _ _ P Q]
  simp_rw [E _ _ (ha _) (hb _),Finset.sum_add_distrib]
  exact add_le_add (cg_robust_log_sum a b ha hb) (cg_robust_log_sum b a hb ha)

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustAvg {X : Type*} [Fintype X] (g : X → ℝ) :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x,g x

noncomputable def cgRobustEntropy {X : Type*} [Fintype X] (g : X → ℝ) :=
  cgRobustAvg (fun x => g x * Real.log (g x)) - cgRobustAvg g * Real.log (cgRobustAvg g)

theorem cg_robust_avg_pos {X : Type*} [Fintype X] [Nonempty X]
    (g : X → ℝ) (H : ∀ i, 0 < g i) : 0 < cgRobustAvg g := by
  unfold cgRobustAvg
  have P : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr P) (Finset.sum_pos (fun i _ => H i) Finset.univ_nonempty)

theorem cg_robust_avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    cgRobustAvg (fun i => f i - g i) = cgRobustAvg f - cgRobustAvg g := by
  simp only [cgRobustAvg,Finset.sum_sub_distrib,mul_sub]

theorem cg_robust_avg_mul_const {X : Type*} [Fintype X] (f : X → ℝ) (r : ℝ) :
    cgRobustAvg (fun i => f i*r) = cgRobustAvg f*r := by
  simp [cgRobustAvg,← Finset.sum_mul,mul_assoc]

theorem cg_robust_avg_const_mul {X : Type*} [Fintype X] (f : X → ℝ) (r : ℝ) :
    cgRobustAvg (fun i => r*f i) = r*cgRobustAvg f := by
  simp [cgRobustAvg,← Finset.mul_sum,mul_left_comm]

theorem cg_robust_avg_mono {X : Type*} [Fintype X] {f g : X → ℝ}
    (H : ∀ i,f i≤g i) : cgRobustAvg f≤cgRobustAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => H i)) (by positivity)

theorem cg_robust_avg_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : cgRobustAvg (fun i => f (e i)) = cgRobustAvg f := by
  unfold cgRobustAvg
  rw [Fintype.card_congr e, e.sum_comp f]

theorem cg_robust_avg_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X×Y → ℝ) :
    cgRobustAvg f = cgRobustAvg (fun i : X => cgRobustAvg (fun j : Y => f (i,j))) := by
  unfold cgRobustAvg
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv,← Finset.mul_sum,← Finset.sum_product',Finset.univ_product_univ]
  ring

/-- Decomposition of finite entropy into the entropy of fiber means and
the mean of the entropies within the fibers of a product. -/
theorem cg_robust_entropy_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X×Y → ℝ) :
    cgRobustEntropy f =
      cgRobustEntropy (fun i : X => cgRobustAvg (fun j : Y => f (i,j))) +
      cgRobustAvg (fun i : X => cgRobustEntropy (fun j : Y => f (i,j))) := by
  simp only [cgRobustEntropy,cg_robust_avg_sub]
  rw [cg_robust_avg_product (fun x => f x * Real.log (f x)), cg_robust_avg_product f]
  ring

theorem cg_robust_avg_log_le {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (H : ∀ i,0 < f i) :
    cgRobustAvg (fun i => Real.log (f i)) ≤ Real.log (cgRobustAvg f) := by
  let m := (Fintype.card X : ℝ)
  let A := ∑ i,f i
  have P : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have Q : 0 < A := Finset.sum_pos (fun i _ => H i) Finset.univ_nonempty
  have L := cg_robust_log_sum (fun _ : X => 1) f (fun _ => zero_lt_one) H
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul] at L
  simp_rw [Real.log_div one_ne_zero (H _).ne',Real.log_one,zero_sub,Finset.sum_neg_distrib] at L
  change m*Real.log (m/A) ≤ -(∑ i,Real.log (f i)) at L
  rw [Real.log_div P.ne' Q.ne'] at L
  change m⁻¹*(∑ i, Real.log (f i)) ≤ Real.log (m⁻¹*A)
  rw [← div_eq_inv_mul,div_le_iff₀ P,← div_eq_inv_mul,Real.log_div Q.ne' P.ne']
  linarith

/-- The entropy of positive masses is bounded by the average entropy pair
over all ordered pairs in the same finite set. -/
theorem cg_robust_entropy_complete {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (H : ∀ i,0 < f i) :
    cgRobustEntropy f ≤ (1/2:ℝ) *
      cgRobustAvg (fun z : X×X => cgRobustEntropyPair (f z.1) (f z.2)) := by
  let A := cgRobustAvg f
  let L := cgRobustAvg (fun i => Real.log (f i))
  let T := cgRobustAvg (fun i => f i * Real.log (f i))
  have C : 0 < A := cg_robust_avg_pos f H
  have E : cgRobustAvg (fun z : X×X => cgRobustEntropyPair (f z.1) (f z.2)) = 2*(T-A*L) := by
    have card_ne : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X).ne'
    have cn (r : ℝ) : cgRobustAvg (fun _ : X => r) = r := by
      simp only [cgRobustAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ card_ne,one_mul]
    rw [cg_robust_avg_product]
    have F (i j : X) : cgRobustEntropyPair (f i) (f j) =
        f i*Real.log (f i)-f i*Real.log (f j)-(f j*Real.log (f i)-f j*Real.log (f j)) := by
      unfold cgRobustEntropyPair
      ring
    simp_rw [F,cg_robust_avg_sub,cn,cg_robust_avg_const_mul,cg_robust_avg_mul_const]
    rw [cg_robust_avg_const_mul (fun i : X => Real.log (f i)) (cgRobustAvg f)]
    change T-A*L-(A*L-T) = _
    ring
  rw [E]
  have B := mul_le_mul_of_nonneg_left (cg_robust_avg_log_le f H) C.le
  change T-A*Real.log A ≤ (1/2:ℝ)*(2*(T-A*L))
  linarith

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

abbrev cgRobustExcept {X : Type*} (i : X) := { j : X // j ≠ i }

def cgRobustFixPerm {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) : Equiv.Perm X := Equiv.Perm.ofSubtype p

@[simp] theorem cg_robust_fix_perm_apply {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) : cgRobustFixPerm i p i = i := by
  exact Equiv.Perm.ofSubtype_apply_of_not_mem p (by simp)

theorem cg_robust_fix_perm_other {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) (j : cgRobustExcept i) :
    cgRobustFixPerm i p j = p j := by
  exact Equiv.Perm.ofSubtype_apply_of_mem p j.property

noncomputable def cgRobustRestrict {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm X) (hi : p i = i) : Equiv.Perm (cgRobustExcept i) :=
  p.subtypePerm (fun j => ⟨fun H eq => H (eq ▸ hi), fun H eq => H (p.injective (eq.trans hi.symm))⟩)

theorem cg_robust_fix_restrict {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm X) (hi : p i=i) :
    cgRobustFixPerm i (cgRobustRestrict i p hi) = p := by
  ext j
  by_cases E : j=i
  · subst j; simp [hi]
  · have H := cg_robust_fix_perm_other i (cgRobustRestrict i p hi) ⟨j,E⟩
    exact H

theorem cg_robust_restrict_fix {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) (hi : cgRobustFixPerm i p i = i) :
    cgRobustRestrict i (cgRobustFixPerm i p) hi = p := by
  ext j
  exact cg_robust_fix_perm_other i p j

def cgRobustPermFiber {X : Type*} [DecidableEq X] (i y : X)
    (q : Equiv.Perm (cgRobustExcept i)) : Equiv.Perm X :=
  (cgRobustFixPerm i q).trans (Equiv.swap i y)

@[simp] theorem cg_robust_perm_fiber_apply {X : Type*} [DecidableEq X] (i y : X)
    (q : Equiv.Perm (cgRobustExcept i)) : cgRobustPermFiber i y q i = y := by
  simp [cgRobustPermFiber]

/-- Every permutation splits into its value at one fixed position and a
permutation of the complement. All fibers are exactly uniform. -/
noncomputable def cgRobustPermSplit {X : Type*} [DecidableEq X] (i : X) :
    (X × Equiv.Perm (cgRobustExcept i)) ≃ Equiv.Perm X where
  toFun p := cgRobustPermFiber i p.1 p.2
  invFun p := ⟨p i, cgRobustRestrict i (p.trans (Equiv.swap i (p i))) (by simp)⟩
  left_inv p := by
    obtain ⟨y,q⟩ := p
    have H : (cgRobustPermFiber i y q).trans (Equiv.swap i y) = cgRobustFixPerm i q := by
      ext k
      simp [cgRobustPermFiber]
    apply Prod.ext
    · simp
    · simp only [cg_robust_perm_fiber_apply]
      apply Equiv.ext
      intro j
      apply Subtype.ext
      change ((cgRobustPermFiber i y q).trans (Equiv.swap i y)) j = q j
      rw [H,cg_robust_fix_perm_other]
  right_inv p := by
    simp only [cgRobustPermFiber]
    rw [cg_robust_fix_restrict]
    ext k
    simp

theorem cg_robust_avg_perm_fibers {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : Equiv.Perm X → ℝ) :
    cgRobustAvg f = cgRobustAvg (fun y : X => cgRobustAvg (fun q => f (cgRobustPermFiber i y q))) := by
  rw [← cg_robust_avg_equiv (cgRobustPermSplit i) f, cg_robust_avg_product]
  rfl

theorem cg_robust_entropy_perm_fibers {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : Equiv.Perm X → ℝ) :
    cgRobustEntropy f =
      cgRobustEntropy (fun y : X => cgRobustAvg (fun q => f (cgRobustPermFiber i y q))) +
      cgRobustAvg (fun y : X => cgRobustEntropy (fun q => f (cgRobustPermFiber i y q))) := by
  have E (e : X × Equiv.Perm (cgRobustExcept i) ≃ Equiv.Perm X) :
      cgRobustEntropy (fun z => f (e z)) = cgRobustEntropy f := by
    unfold cgRobustEntropy
    rw [cg_robust_avg_equiv e (fun x => f x * Real.log (f x)), cg_robust_avg_equiv e f]
  rw [← E (cgRobustPermSplit i)]
  exact cg_robust_entropy_product (fun p => f ((cgRobustPermSplit i) p))

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_entropy_pair_homogeneous (t a b : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    cgRobustEntropyPair (t*a) (t*b) = t*cgRobustEntropyPair a b := by
  unfold cgRobustEntropyPair
  rw [Real.log_mul ht.ne' ha.ne',Real.log_mul ht.ne' hb.ne']
  ring

theorem cg_robust_entropy_pair_avg {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) (P : ∀ i,0 < f i) (Q : ∀ i,0 < g i) :
    cgRobustEntropyPair (cgRobustAvg f) (cgRobustAvg g) ≤
      cgRobustAvg (fun i => cgRobustEntropyPair (f i) (g i)) := by
  have C : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold cgRobustAvg
  rw [cg_robust_entropy_pair_homogeneous _ _ _ (inv_pos.mpr C)
    (Finset.sum_pos (fun i _ => P i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => Q i) Finset.univ_nonempty)]
  exact mul_le_mul_of_nonneg_left (cg_robust_entropy_pair_log_sum f g P Q) (inv_pos.mpr C).le

noncomputable def cgRobustFiberEquiv {X : Type*} [DecidableEq X] (i y : X) :
    Equiv.Perm (cgRobustExcept i) ≃ {p : Equiv.Perm X // p i=y} where
  toFun p := ⟨cgRobustPermFiber i y p,by simp⟩
  invFun p := ((cgRobustPermSplit i).symm p.val).2
  left_inv p := congrArg Prod.snd ((cgRobustPermSplit i).symm_apply_apply (y,p))
  right_inv p := by
    apply Subtype.ext
    have H := (cgRobustPermSplit i).apply_symm_apply p.val
    have Y : ((cgRobustPermSplit i).symm p.val).1=y := p.property
    change cgRobustPermFiber i y ((cgRobustPermSplit i).symm p.val).2 = p.val
    exact (congrArg (fun a => cgRobustPermFiber i a ((cgRobustPermSplit i).symm p.val).2) Y.symm).trans H

def cgRobustRelabelFiber {X : Type*} [DecidableEq X] (i y z : X) :
    {p : Equiv.Perm X // p i=y} ≃ {p : Equiv.Perm X // p i=z} where
  toFun p := ⟨p.val.trans (Equiv.swap y z),by simp [p.property]⟩
  invFun p := ⟨p.val.trans (Equiv.swap y z),by simp [p.property]⟩
  left_inv p := by ext j; simp
  right_inv p := by ext j; simp

noncomputable def cgRobustCouple {X : Type*} [DecidableEq X] (i y z : X) :
    Equiv.Perm (cgRobustExcept i) ≃ Equiv.Perm (cgRobustExcept i) :=
  (cgRobustFiberEquiv i y).trans ((cgRobustRelabelFiber i y z).trans (cgRobustFiberEquiv i z).symm)

theorem cg_robust_couple_action {X : Type*} [DecidableEq X] (i y z : X)
    (q : Equiv.Perm (cgRobustExcept i)) :
    cgRobustPermFiber i z (cgRobustCouple i y z q) =
      (cgRobustPermFiber i y q).trans (Equiv.swap y z) := by
  have H := (cgRobustFiberEquiv i z).apply_symm_apply
    (cgRobustRelabelFiber i y z (cgRobustFiberEquiv i y q))
  exact congrArg Subtype.val H

theorem cg_robust_swap_conjugate {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (i z : X) :
    p.trans (Equiv.swap (p i) z) = (Equiv.swap i (p.symm z)).trans p := by
  ext j
  by_cases a : j=i
  · subst j; simp
  · by_cases b : j=p.symm z
    · subst j; simp
    · have h : p j ≠ p i := fun E => a (p.injective E)
      have k : p j ≠ z := fun E => b (by simpa using congrArg p.symm E)
      simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne h k]

theorem cg_robust_fiber_pair_bound {X : Type*} [Fintype X] [DecidableEq X]
    (i y z : X) (u : Equiv.Perm X → ℝ) (pos : ∀ p, 0 < u p) :
    cgRobustEntropyPair
      (cgRobustAvg (fun q => u (cgRobustPermFiber i y q)))
      (cgRobustAvg (fun q => u (cgRobustPermFiber i z q))) ≤
      cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustEntropyPair (u p) (u ((Equiv.swap i (p.symm z)).trans p))) := by
  rw [← cg_robust_avg_equiv (cgRobustCouple i y z) (fun q => u (cgRobustPermFiber i z q))]
  apply (cg_robust_entropy_pair_avg _ _ (fun _ => pos _) (fun _ => pos _)).trans_eq
  congr 1
  funext q
  rw [cg_robust_couple_action]
  let p := cgRobustPermFiber i y q
  have E : p i = y := cg_robust_perm_fiber_apply _ _ _
  have K : p.trans (Equiv.swap y z) = (Equiv.swap i (p.symm z)).trans p := by
    conv_lhs => rw [← E]
    exact cg_robust_swap_conjugate p i z
  exact congrArg (fun s => cgRobustEntropyPair (u p) (u s)) K

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    cgRobustAvg (fun i => cgRobustAvg (fun j => f i j)) =
      cgRobustAvg (fun j => cgRobustAvg (fun i => f i j)) := by
  unfold cgRobustAvg
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

noncomputable def cgRobustSwapCost {X : Type*} [DecidableEq X] (u : Equiv.Perm X → ℝ)
    (p : Equiv.Perm X) (i j : X) :=
  cgRobustEntropyPair (u p) (u ((Equiv.swap i j).trans p))

theorem cg_robust_outer_entropy_bound {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (i : X) (u : Equiv.Perm X → ℝ) (pos : ∀ p, 0 < u p) :
    cgRobustEntropy (fun y : X => cgRobustAvg (fun q => u (cgRobustPermFiber i y q))) ≤
      (1/2:ℝ) * (Fintype.card X : ℝ)⁻¹ *
        cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j) := by
  let m (y : X) := cgRobustAvg (fun q => u (cgRobustPermFiber i y q))
  have M (y : X) : 0 < m y := cg_robust_avg_pos _ (fun _ => pos _)
  apply (cg_robust_entropy_complete m M).trans
  rw [cg_robust_avg_product]
  have F (y z : X) := cg_robust_fiber_pair_bound i y z u pos
  have B : (cgRobustAvg (fun y : X => cgRobustAvg (fun z : X => cgRobustEntropyPair (m y) (m z)))) ≤
      cgRobustAvg (fun y : X => cgRobustAvg (fun z : X => cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustSwapCost u p i (p.symm z)))) :=
    cg_robust_avg_mono (fun y => cg_robust_avg_mono (fun z => F y z))
  apply (mul_le_mul_of_nonneg_left B (by norm_num)).trans_eq
  have H (y : X) :
      cgRobustAvg (fun z : X => cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustSwapCost u p i (p.symm z))) =
      cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        (Fintype.card X : ℝ)⁻¹ * ∑ j,cgRobustSwapCost u p i j) := by
    rw [cg_robust_avg_comm]
    congr 1
    funext q
    exact cg_robust_avg_equiv (cgRobustPermFiber i y q).symm
      (fun j => cgRobustSwapCost u (cgRobustPermFiber i y q) i j)
  simp_rw [H]
  rw [← cg_robust_avg_perm_fibers i
    (fun p => (Fintype.card X : ℝ)⁻¹ * ∑ j,cgRobustSwapCost u p i j),
    cg_robust_avg_const_mul]
  ring

@[simp] theorem cg_robust_swap_cost_diag {X : Type*} [DecidableEq X]
    (u : Equiv.Perm X → ℝ) (p : Equiv.Perm X) (i : X) :
    cgRobustSwapCost u p i i = 0 := by
  simp [cgRobustSwapCost,cgRobustEntropyPair]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_sum_complement {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : X → ℝ) :
    (∑ j : cgRobustExcept i, f j) = ∑ j : X, if j ≠ i then f j else 0 := by
  rw [← Finset.sum_filter (fun j => j ≠ i)]
  exact (Finset.sum_subtype _ (by simp) f).symm

/-- An ordered pair of distinct positions remains in exactly m-2 complements
of one point. Diagonal weights are zero, so no independent diagonal term
survives. -/
theorem cg_robust_count_excluded_pairs {X : Type*} [Fintype X] [DecidableEq X]
    (c : X → X → ℝ) (diag : ∀ i,c i i=0) :
    (∑ i : X, ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i, c j k) =
      ((Fintype.card X-2 : ℕ) : ℝ) * ∑ j : X, ∑ k : X,c j k := by
  classical
  have E (i : X) :
      (∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,c j k) =
        ∑ j : X, ∑ k : X, if j ≠ i ∧ k ≠ i then c j k else 0 := by
    simp_rw [cg_robust_sum_complement i]
    rw [cg_robust_sum_complement i (fun j => ∑ k : X, if k ≠ i then c j k else 0)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases J : j=i <;> simp [J]
  simp_rw [E]
  rw [Finset.sum_comm]
  have C (j k : X) :
      (∑ i : X, if j ≠ i ∧ k ≠ i then c j k else 0) =
        ((Fintype.card X-2 : ℕ) : ℝ) * c j k := by
    by_cases J : j=k
    · subst k
      simp [diag]
    · rw [← Finset.sum_filter (fun i => j ≠ i ∧ k ≠ i)]
      have S : (Finset.univ.filter (fun i => j ≠ i ∧ k ≠ i) : Finset X) =
          (Finset.univ.erase j).erase k := by
        ext i
        simp [Finset.mem_erase,ne_comm,and_comm]
      rw [S,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (by simp [Ne.symm J]),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => C j k)

theorem cg_robust_fiber_swap {X : Type*} [DecidableEq X]
    (i y : X) (q : Equiv.Perm (cgRobustExcept i)) (j k : cgRobustExcept i) :
    cgRobustPermFiber i y ((Equiv.swap j k).trans q) =
      (Equiv.swap (j : X) (k : X)).trans (cgRobustPermFiber i y q) := by
  change ((Equiv.Perm.ofSubtype (q * Equiv.swap j k)).trans (Equiv.swap i y)) =
    (Equiv.swap (j : X) (k : X)).trans ((Equiv.Perm.ofSubtype q).trans (Equiv.swap i y))
  rw [map_mul,Equiv.Perm.ofSubtype_swap_eq]
  rfl

theorem cg_robust_card_except {X : Type*} [Fintype X] [DecidableEq X] (i : X) :
    Fintype.card (cgRobustExcept i) = Fintype.card X-1 := by
  rw [Fintype.card_subtype_compl]
  have E : Fintype.card {x : X // x=i} = 1 :=
    Fintype.card_unique
  rw [E]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

universe u
theorem cg_robust_avg_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    cgRobustAvg (fun i => f i + g i) = cgRobustAvg f + cgRobustAvg g := by
  simp only [cgRobustAvg,Finset.sum_add_distrib,mul_add]

theorem cg_robust_avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    cgRobustAvg (fun _ : X => c) = c := by
  have E : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X).ne'
  simp only [cgRobustAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ E,one_mul]

theorem cg_robust_avg_sum {X Y : Type*} [Fintype X]
    (F : Finset Y) (f : X → Y → ℝ) :
    cgRobustAvg (fun i => ∑ j ∈ F,f i j) = ∑ j ∈ F,cgRobustAvg (fun i => f i j) := by
  unfold cgRobustAvg
  rw [← Finset.mul_sum,Finset.sum_comm]

noncomputable def cgRobustDirichlet {X : Type*} [Fintype X] [DecidableEq X]
    (u : Equiv.Perm X → ℝ) :=
  cgRobustAvg (fun p => ∑ i : X,∑ j : X,cgRobustSwapCost u p i j)

theorem cg_robust_pair_nonnegative (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0 ≤ cgRobustEntropyPair a b := by
  unfold cgRobustEntropyPair
  by_cases H : a≤b
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr H)
      (sub_nonpos.mpr (Real.log_le_log ha H))
  · have K := (le_of_not_ge H)
    exact mul_nonneg (sub_nonneg.mpr K) (sub_nonneg.mpr (Real.log_le_log hb K))

theorem cg_robust_dirichlet_nonnegative {X : Type*} [Fintype X] [DecidableEq X]
    (u : Equiv.Perm X → ℝ) (pos : ∀ p,0<u p) :
    0 ≤ cgRobustDirichlet u := by
  unfold cgRobustDirichlet cgRobustAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => cg_robust_pair_nonnegative _ _ (pos _) (pos _)))))

set_option maxHeartbeats 1500000 in
theorem cg_robust_perm_entropy_step {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (m2 : 2 ≤ Fintype.card X) (u : Equiv.Perm X → ℝ) (pos : ∀ p,0<u p)
    (ih : ∀ i : X, ∀ g : Equiv.Perm (cgRobustExcept i) → ℝ, (∀ p,0<g p) →
      cgRobustEntropy g ≤ (2*(Fintype.card (cgRobustExcept i):ℝ))⁻¹ * cgRobustDirichlet g) :
    cgRobustEntropy u ≤ (2*(Fintype.card X:ℝ))⁻¹ * cgRobustDirichlet u := by
  let m := (Fintype.card X:ℝ)
  let c := (2*(m-1))⁻¹
  let D := cgRobustDirichlet u
  have mp : 0 < m := by dsimp [m]; exact_mod_cast (show 0<Fintype.card X by omega)
  have mm : 1 < m := by dsimp [m]; exact_mod_cast (show 1<Fintype.card X by omega)
  have cp : 0 < c := by dsimp [c]; positivity
  have E (i : X) :
      cgRobustEntropy u ≤ (1/2:ℝ)*m⁻¹*(cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j)) +
        c * cgRobustAvg (fun p => ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,
          cgRobustSwapCost u p j k) := by
    rw [cg_robust_entropy_perm_fibers i u]
    apply add_le_add (cg_robust_outer_entropy_bound i u pos)
    have R (y : X) :
        cgRobustEntropy (fun q => u (cgRobustPermFiber i y q)) ≤
          c * cgRobustAvg (fun q => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
            cgRobustSwapCost u (cgRobustPermFiber i y q) j k) := by
      have H := ih i (fun q => u (cgRobustPermFiber i y q)) (fun _ => pos _)
      rw [cg_robust_card_except, Nat.cast_sub (show 1≤Fintype.card X by omega), Nat.cast_one] at H
      dsimp [c,m,cgRobustDirichlet] at *
      simpa only [cgRobustSwapCost,cg_robust_fiber_swap] using H
    apply (cg_robust_avg_mono R).trans_eq
    rw [cg_robust_avg_const_mul]
    congr 1
    exact (cg_robust_avg_perm_fibers i (fun p => ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k)).symm
  have A := cg_robust_avg_mono E
  rw [cg_robust_avg_const,cg_robust_avg_add,cg_robust_avg_const_mul,cg_robust_avg_const_mul] at A
  have T : cgRobustAvg (fun i : X => cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j)) = m⁻¹*D := by
    rw [cg_robust_avg_comm]
    change cgRobustAvg (fun p => m⁻¹ * ∑ i : X,∑ j,cgRobustSwapCost u p i j) = _
    rw [cg_robust_avg_const_mul]
    rfl
  have S : (cgRobustAvg (fun i : X => cgRobustAvg (fun p => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k))) = m⁻¹*((m-2)*D) := by
    change m⁻¹ * (∑ i : X,cgRobustAvg (fun p => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k)) = _
    rw [← cg_robust_avg_sum]
    have H (p : Equiv.Perm X) :
        (∑ i : X,∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,cgRobustSwapCost u p j k) =
        (m-2)* (∑ j : X, ∑ k : X,cgRobustSwapCost u p j k) := by
      have B := cg_robust_count_excluded_pairs (fun j k => cgRobustSwapCost u p j k)
        (fun j => cg_robust_swap_cost_diag u p j)
      simpa only [Nat.cast_sub m2,Nat.cast_ofNat,m] using B
    simp_rw [H]
    rw [cg_robust_avg_const_mul]
    rfl
  rw [T,S] at A
  have coeff : (1/2:ℝ)*m⁻¹*m⁻¹+c*m⁻¹*(m-2) ≤ (2*m)⁻¹ := by
    have B : 0 < m-1 := by linarith
    dsimp [c]
    field_simp [mp.ne', B.ne'] <;> nlinarith
  have Z : 0≤D := cg_robust_dirichlet_nonnegative u pos
  exact A.trans (by
    convert mul_le_mul_of_nonneg_right coeff Z using 1 <;> ring)

set_option maxHeartbeats 1900000 in
/-- Modified log-Sobolev inequality for uniform permutations, with ordered
transposition energy. This is proved by conditioning, not assumed. -/
theorem cg_robust_perm_mlsi {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (u : Equiv.Perm X → ℝ) (pos : ∀ p,0<u p) :
    cgRobustEntropy u ≤ (2*(Fintype.card X:ℝ))⁻¹ * cgRobustDirichlet u := by
  let P (n : ℕ) := ∀ (Y : Type u) [Fintype Y] [DecidableEq Y] [Nonempty Y],
    Fintype.card Y = n → ∀ g : Equiv.Perm Y → ℝ, (∀ p,0<g p) →
      cgRobustEntropy g ≤ (2*(Fintype.card Y:ℝ))⁻¹ * cgRobustDirichlet g
  have run (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Y _ _ _ card g gpos
      by_cases m2 : 2 ≤ Fintype.card Y
      · apply cg_robust_perm_entropy_step m2 g gpos
        intro i v h
        have C := cg_robust_card_except i
        letI : Nonempty (cgRobustExcept i) := Fintype.card_pos_iff.mp (by omega)
        exact ih (Fintype.card (cgRobustExcept i)) (by omega) _ rfl v h
      · have SS : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have eq : g = fun _ => g (Equiv.refl Y) := by
          funext p
          congr 1
          ext x
          exact SS.elim _ _
        have Z : cgRobustEntropy g=0 := by rw [eq]; simp [cgRobustEntropy,cg_robust_avg_const]
        rw [Z]
        exact mul_nonneg (by positivity) (cg_robust_dirichlet_nonnegative g gpos)
  exact run (Fintype.card X) X rfl u pos

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_entropy_pair_comm (a b : ℝ) :
    cgRobustEntropyPair a b = cgRobustEntropyPair b a := by
  unfold cgRobustEntropyPair; ring

theorem cg_robust_expair_le (x y : ℝ) :
    cgRobustEntropyPair (Real.exp x) (Real.exp y) ≤
      (x-y)^2*(Real.exp x+Real.exp y) := by
  have P (a b : ℝ) (H : b≤a) : cgRobustEntropyPair (Real.exp a) (Real.exp b) ≤
      (a-b)^2*(Real.exp a+Real.exp b) := by
    have B : (Real.exp a-Real.exp b) ≤ Real.exp a*(a-b) := by
      have E : Real.exp a * Real.exp (b-a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
      have L := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_nonneg a)
      rw [E] at L
      linarith
    unfold cgRobustEntropyPair
    rw [Real.log_exp,Real.log_exp]
    apply (mul_le_mul_of_nonneg_right B (sub_nonneg.mpr H)).trans
    calc
      _ = (a-b)^2*Real.exp a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.exp_nonneg b]) (sq_nonneg _)
  rcases le_total y x with h|h
  · exact P x y h
  · rw [cg_robust_entropy_pair_comm]
    have E : (x-y)^2*(Real.exp x+Real.exp y) = (y-x)^2*(Real.exp y+Real.exp x) := by ring
    rw [E]
    exact P y x h

theorem cg_robust_swap_avg_symm {X : Type*} [Fintype X] [DecidableEq X]
    (i j : X) (f : Equiv.Perm X → ℝ) :
    cgRobustAvg (fun p => f ((Equiv.swap i j).trans p)) = cgRobustAvg f :=
  cg_robust_perm_precomposition f (Equiv.swap i j)

theorem cg_robust_swap_twice {X : Type*} [DecidableEq X] (i j : X) (p : Equiv.Perm X) :
    (Equiv.swap i j).trans ((Equiv.swap i j).trans p) = p := by
  ext k
  simp

set_option maxHeartbeats 1300000 in
/-- Apply the permutation entropy bound to a positive exponential. The
result depends only on the uniform deterministic squared-swap bound. -/
theorem cg_robust_entropy_exp_bound {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) :
    cgRobustEntropy (fun p => Real.exp (t*f p)) ≤
      (V/(Fintype.card X:ℝ))*t^2*cgRobustAvg (fun p => Real.exp (t*f p)) := by
  let e (p : Equiv.Perm X) := Real.exp (t*f p)
  let d (p : Equiv.Perm X) (i j : X) := (f p-f ((Equiv.swap i j).trans p))^2
  let m := (Fintype.card X:ℝ)
  have mp : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have ep (p : Equiv.Perm X) : 0 < e p := Real.exp_pos _
  have P (p : Equiv.Perm X) (i j : X) :
      cgRobustSwapCost e p i j ≤ t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p)) := by
    unfold cgRobustSwapCost
    have H := cg_robust_expair_le (t*f p) (t*f ((Equiv.swap i j).trans p))
    apply H.trans_eq
    dsimp [d,e]
    ring
  have E (i j : X) :
    cgRobustAvg (fun p => d p i j*e ((Equiv.swap i j).trans p)) =
      cgRobustAvg (fun p => d p i j*e p) := by
    rw [← cg_robust_swap_avg_symm i j (fun p => d p i j*e p)]
    congr 1
    funext p
    have D : d ((Equiv.swap i j).trans p) i j=d p i j := by
      unfold d
      rw [cg_robust_swap_twice]
      ring
    simp [D]
  apply (cg_robust_perm_mlsi e ep).trans
  have U : cgRobustDirichlet e ≤
      cgRobustAvg (fun p => ∑ i : X,∑ j : X,t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p))) :=
    cg_robust_avg_mono (fun p => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => P p i j)))
  have S : cgRobustAvg (fun p => ∑ i : X,∑ j : X,
      t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p))) ≤
      2*t^2*V*cgRobustAvg e := by
    rw [cg_robust_avg_sum]
    simp_rw [cg_robust_avg_sum, cg_robust_avg_const_mul,cg_robust_avg_add,E]
    have K (i j : X) :
        t^2*(cgRobustAvg (fun p => d p i j*e p)+cgRobustAvg (fun p => d p i j*e p)) =
          (2*t^2)*cgRobustAvg (fun p => d p i j*e p) := by ring
    simp_rw [K,← Finset.mul_sum,← cg_robust_avg_sum]
    rw [mul_assoc (2*t^2) V]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ 2*t^2 by positivity)
    rw [← cg_robust_avg_const_mul]
    apply cg_robust_avg_mono
    intro p
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (grad p) (ep p).le
  apply (mul_le_mul_of_nonneg_left (U.trans S) (by positivity)).trans_eq
  change (2*m)⁻¹*(2*t^2*V*cgRobustAvg e) = _
  field_simp [mp.ne'] <;> ring

end CondGeoVerif.Supplement

open Filter Set
open scoped Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1300000 in
/-- Scalar Herbst inequality. The derivative control of F(t)/t is integrated
on the positive half-line, then the secant limit at zero is used. -/
theorem cg_robust_herbst_scalar (F F' : ℝ → ℝ) (a : ℝ) (atZero : F 0=0)
    (diff : ∀ t,HasDerivAt F (F' t) t)
    (energy : ∀ t,0<t → t*F' t-F t≤a*t^2)
    (t : ℝ) (tp : 0 < t) :
    F t ≤ F' 0*t + a*t^2 := by
  let G (s : ℝ) := F s/s-a*s
  let DG (s : ℝ) := (F' s*s-F s)/s^2-a
  have B (s : ℝ) (sp : 0<s) : HasDerivAt G (DG s) s := by
    simpa only [G,DG,id, Pi.div_def, Pi.sub_def,mul_one] using
      (((diff s).div (hasDerivAt_id s) sp.ne').sub ((hasDerivAt_id s).const_mul a))
  have ant : AntitoneOn G (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
    · exact fun s hs => (B s hs).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun s hs => (B s hs).hasDerivWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro s hs
      have Q : 0 < s := hs
      apply sub_nonpos.mpr
      exact (div_le_iff₀ (sq_pos_of_pos Q)).mpr (by simpa [mul_comm] using energy s Q)
  have lim1 : Tendsto (fun s => F s/s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    have H := (hasDerivAt_iff_tendsto_slope.mp (diff 0))
    rw [slope_fun_def_field,atZero] at H
    simp only [sub_zero] at H
    apply H.mono_left
    apply nhdsWithin_mono
    intro x hx
    exact (ne_of_gt hx.1)
  have lim2 : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => a*s) 0 :=
      continuousAt_const.mul continuousAt_id
    have E : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (a*0)) := H.continuousWithinAt
    simpa only [mul_zero] using E
  have lim : Tendsto G (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    simpa only [G,sub_zero] using lim1.sub lim2
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) t] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo tp.ne]
    exact ⟨le_rfl,tp.le⟩
  have bound : G t ≤ F' 0 :=
    ge_of_tendsto lim (eventually_mem_nhdsWithin.mono (fun s hs => ant hs.1 tp hs.2.le))
  have J : F t/t ≤ F' 0+a*t := by dsimp [G] at bound; linarith
  have K := (div_le_iff₀ tp).mp J
  nlinarith

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMGF {Y : Type*} [Fintype Y] (f : Y → ℝ) (t : ℝ) :=
  cgRobustAvg (fun p => Real.exp (t*f p))

theorem cg_robust_mgf_pos {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (t : ℝ) : 0 < cgRobustMGF f t :=
  cg_robust_avg_pos _ (fun _ => Real.exp_pos _)

theorem cg_robust_mgf_deriv {Y : Type*} [Fintype Y] (f : Y → ℝ) (t : ℝ) :
    HasDerivAt (cgRobustMGF f)
      (cgRobustAvg (fun p => f p*Real.exp (t*f p))) t := by
  unfold cgRobustMGF cgRobustAvg
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have B := ((hasDerivAt_id t).mul_const (f i)).exp
  simpa only [id,one_mul,mul_one,mul_comm] using B

set_option maxHeartbeats 1300000 in
theorem cg_robust_perm_log_mgf {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) (tp : 0<t) :
    Real.log (cgRobustMGF f t) ≤ cgRobustAvg f*t + (V/(Fintype.card X:ℝ))*t^2 := by
  let Z := cgRobustMGF f
  let D (t : ℝ) := cgRobustAvg (fun p => f p*Real.exp (t*f p))
  let F (t : ℝ) := Real.log (Z t)
  let dF (t : ℝ) := D t/Z t
  let a := V/(Fintype.card X:ℝ)
  have Z0 : Z 0=1 := by simp [Z,cgRobustMGF,cg_robust_avg_const]
  have F0 : F 0=0 := by simp [F,Z0]
  have D0 : dF 0=cgRobustAvg f := by simp [dF,D,Z0]
  have deriv (s : ℝ) : HasDerivAt F (dF s) s :=
    (cg_robust_mgf_deriv f s).log (cg_robust_mgf_pos f s).ne'
  have E (s : ℝ) (sp : 0<s) : s*dF s-F s ≤ a*s^2 := by
    have H := cg_robust_entropy_exp_bound f V grad s
    unfold cgRobustEntropy at H
    simp_rw [Real.log_exp] at H
    have K : (cgRobustAvg (fun p => Real.exp (s*f p)*(s*f p))) = s*D s := by
      conv_lhs =>
        arg 1
        ext p
        rw [show Real.exp (s*f p)*(s*f p)=s*(f p*Real.exp (s*f p)) by ring]
      exact cg_robust_avg_const_mul _ _
    rw [K] at H
    change s*D s-Z s*F s ≤ a*s^2*Z s at H
    have P := cg_robust_mgf_pos f s
    -- Cancel the normalizer without losing the sign.
    dsimp [dF]
    change 0 < Z s at P
    rw [← mul_div_assoc]
    apply le_of_mul_le_mul_right _ P
    rw [sub_mul,div_mul_cancel₀ _ P.ne']
    simpa only [mul_comm (F s)] using H
  exact (cg_robust_herbst_scalar F dF a F0 deriv E t tp).trans_eq (by rw [D0])

theorem cg_robust_perm_centered_mgf {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) :
    cgRobustMGF (fun p => f p - cgRobustAvg f) t ≤
      Real.exp ((V/(Fintype.card X:ℝ))*t^2) := by
  have P (g : Equiv.Perm X → ℝ)
      (B : ∀ p, (∑ i : X,∑ j : X,(g p-g ((Equiv.swap i j).trans p))^2) ≤ V)
      (s : ℝ) (sp : 0<s) :
      cgRobustMGF (fun p => g p-cgRobustAvg g) s ≤ Real.exp ((V/(Fintype.card X:ℝ))*s^2) := by
    have H := cg_robust_perm_log_mgf g V B s sp
    let A := cgRobustAvg g
    have R : cgRobustMGF (fun p => g p-A) s = Real.exp (-(s*A))*cgRobustMGF g s := by
      unfold cgRobustMGF
      simp_rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm _ (Real.exp (-(s*A)))]
      exact cg_robust_avg_const_mul _ _
    rw [R]
    have K := Real.exp_le_exp.mpr H
    rw [Real.exp_log (cg_robust_mgf_pos g s)] at K
    apply (mul_le_mul_of_nonneg_left K (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    dsimp [A]
    ring
  rcases lt_trichotomy t 0 with tn|tz|tp
  · have gn (p : Equiv.Perm X) :
        (∑ i : X,∑ j : X,(-f p - -f ((Equiv.swap i j).trans p))^2) ≤ V := by
      have E (a b : ℝ) : (-a- -b)^2=(a-b)^2 := by ring
      simpa only [E] using grad p
    have H := P (fun p => -f p) gn (-t) (by linarith)
    have A : cgRobustAvg (fun p => -f p) = -cgRobustAvg f := by
      unfold cgRobustAvg
      rw [Finset.sum_neg_distrib,mul_neg]
    rw [A] at H
    have S : cgRobustMGF (fun p => -f p - -cgRobustAvg f) (-t) =
        cgRobustMGF (fun p => f p-cgRobustAvg f) t := by
      unfold cgRobustMGF
      congr 1
      funext p
      congr 1
      ring
    simpa only [S,even_two.neg_pow] using H
  · subst t
    simp [cgRobustMGF,cg_robust_avg_const]
  · exact P f grad t tp

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustLp {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) :=
  (cgRobustAvg (fun i => |f i|^p))^(1/p)

theorem cg_robust_power_le_exp (x p s : ℝ) (x0 : 0 ≤ x) (pp : 0 < p) (sp : 0 < s) :
    x^p ≤ (p/s)^p*Real.exp (s*x) := by
  by_cases H : x=0
  · simp [H,Real.zero_rpow pp.ne']
    positivity
  have P : 0 < x := lt_of_le_of_ne x0 (Ne.symm H)
  let y := s*x/p
  have Y : 0 < y := div_pos (mul_pos sp P) pp
  have L : Real.log y*p ≤ s*x := by
    have B := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos Y) pp.le
    have K : y*p=s*x := div_mul_cancel₀ _ pp.ne'
    linarith
  have A : x = (p/s)*y := by dsimp [y]; field_simp [sp.ne',pp.ne']
  calc
    x^p = (p/s)^p*y^p := by
      conv_lhs => rw [A]
      exact Real.mul_rpow (div_nonneg pp.le sp.le) Y.le
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_def_of_pos Y p ▸ Real.exp_le_exp.mpr L))
      (Real.rpow_nonneg (div_nonneg pp.le sp.le) _)

set_option maxHeartbeats 1300000 in
/-- A positive exponential-moment envelope gives a real Lp bound directly;
no integer rounding, gamma functions or central-moment triangle lemma. -/
theorem cg_robust_lp_of_log_mgf {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (p B a : ℝ) (pp : 0<p) (Bp : 0<B)
    (nonneg : ∀ i,0≤f i) (mean : cgRobustAvg f≤B) (quad : a*p≤B^2)
    (mgf : ∀ t,0<t → Real.log (cgRobustMGF f t)≤cgRobustAvg f*t + a*t^2) :
    cgRobustLp f p ≤ Real.exp 2 * B := by
  let t := p/B
  have tp : 0<t := div_pos pp Bp
  have tB : t*B=p := div_mul_cancel₀ _ Bp.ne'
  have first : cgRobustAvg f*t≤p := (mul_le_mul_of_nonneg_right mean tp.le).trans_eq (by linarith)
  have second : a*t^2≤p := by
    dsimp [t]
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos Bp)).mpr
    have H := mul_le_mul_of_nonneg_right quad pp.le
    nlinarith
  have L : Real.log (cgRobustMGF f t) ≤ 2*p := by linarith [mgf t tp]
  have E := Real.exp_le_exp.mpr L
  rw [Real.exp_log (cg_robust_mgf_pos f t)] at E
  have b : p/t=B := by dsimp [t]; field_simp [pp.ne',Bp.ne']
  have O (i : Y) : |f i|^p≤B^p*Real.exp (t*f i) := by
    rw [abs_of_nonneg (nonneg i), ← b]
    exact cg_robust_power_le_exp _ _ _ (nonneg i) pp tp
  have A := cg_robust_avg_mono O
  rw [cg_robust_avg_const_mul] at A
  change cgRobustAvg (fun i => |f i|^p) ≤ B^p * cgRobustMGF f t at A
  have U := A.trans (mul_le_mul_of_nonneg_left E (Real.rpow_nonneg Bp.le _))
  have Z : 0≤cgRobustAvg (fun i => |f i|^p) := by
    unfold cgRobustAvg
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  unfold cgRobustLp
  apply (Real.rpow_le_rpow Z U (by positivity)).trans_eq
  rw [Real.exp_mul,← Real.mul_rpow Bp.le (Real.exp_pos _).le,
    ← Real.rpow_mul (by positivity : 0≤B*Real.exp 2),mul_one_div_cancel pp.ne',Real.rpow_one]
  ring

theorem cg_robust_avg_le_sqrt_square {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) : cgRobustAvg f ≤ Real.sqrt (cgRobustAvg (fun i => (f i)^2)) := by
  have C : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have B : (cgRobustAvg f)^2≤cgRobustAvg (fun i => (f i)^2) := by
    unfold cgRobustAvg
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq
    field_simp [C.ne'] <;> ring
  have Z : 0 ≤ cgRobustAvg (fun i => (f i)^2) := by
    unfold cgRobustAvg
    exact mul_nonneg (inv_nonneg.mpr C.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith [Real.sq_sqrt Z,Real.sqrt_nonneg (cgRobustAvg (fun i => (f i)^2))]

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Claim 4.6 in the registered double-corruption development. This route
uses a finite permutation entropy argument and real exponential moments. -/
theorem cg_robust_doublecorr_46 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ v : Fin (N * n) → Vec d,
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ ‖u‖ ^ 2) →
        ∀ (h : Vec d) (p : ℝ), 2 ≤ p →
          permLp (N * n) p (gH v h) ≤
            C * (‖h‖ * (1 / Real.sqrt n + Real.sqrt (p / ((N : ℝ) * n)))) := by
  refine ⟨3*Real.exp 2,by positivity,?_⟩
  intro N n d Np np v center cov h p hp
  have P : 0 < p := by linarith
  by_cases Z : h=0
  · subst h
    simp [permLp,permAvg,gH,Real.zero_rpow P.ne',Real.zero_rpow (inv_ne_zero P.ne')]
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr Z
  let f := gH v h
  let m := (N:ℝ)*n
  let a := 8*‖h‖^2/m
  let r := Real.sqrt (p/m)
  let Ninv := 1/Real.sqrt (n:ℝ)
  let B := ‖h‖*(Ninv+3*r)
  have mp : 0 < m := mul_pos (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast (show 0<n by omega))
  have rr : 0≤r := Real.sqrt_nonneg _
  have ns : 0< (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ip : 0<Ninv := div_pos zero_lt_one (Real.sqrt_pos.mpr ns)
  have bp : 0<B := by dsimp [B]; positivity
  have mean : cgRobustAvg f≤B := by
    have H := cg_robust_batch_G_second (show 0<N by omega) (show 0<n by omega) v h center (cov h)
    have Q := (cg_robust_avg_le_sqrt_square f).trans (Real.sqrt_le_sqrt H)
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hn.le] at Q
    apply Q.trans
    unfold B Ninv
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hn.le
  have A : a*p≤B^2 := by
    have D : r^2=p/m := Real.sq_sqrt (div_nonneg P.le mp.le)
    have K : 0≤3*‖h‖*r := by positivity
    have T : 3*‖h‖*r ≤ B := by
      unfold B
      nlinarith [mul_nonneg hn.le ip.le]
    apply le_trans _ (pow_le_pow_left₀ K T 2)
    have F : a*p=8*‖h‖^2*r^2 := by
      rw [D]
      unfold a
      ring
    rw [F]
    nlinarith [mul_nonneg (sq_nonneg ‖h‖) (sq_nonneg r)]
  have nonneg (q : Equiv.Perm (Fin (N*n))) : 0≤f q := by
    unfold f gH
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  letI : Nonempty (Fin (N*n)) := ⟨⟨0,Nat.mul_pos (by omega) (by omega)⟩⟩
  have H := cg_robust_lp_of_log_mgf f p B a P bp nonneg mean A (fun t tp => by
    simpa only [a,m,Fintype.card_fin,Nat.cast_mul] using
      (cg_robust_perm_log_mgf f (8*‖h‖^2)
        (cg_robust_batch_swap_gradient (show 0<N by omega) (show 0<n by omega) v h (cov h)) t tp))
  apply H.trans
  change Real.exp 2 * (‖h‖*(Ninv+3*r)) ≤ 3*Real.exp 2*(‖h‖*(Ninv+r))
  nlinarith [mul_nonneg (mul_nonneg (Real.exp_nonneg 2) hn.le) ip.le]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_avg_abs_power_nonneg {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) :
    0 ≤ cgRobustAvg (fun i => |f i|^p) := by
  unfold cgRobustAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))

theorem cg_robust_lp_mono_exponent {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (p r : ℝ) (pp : 0 < p) (pr : p≤r) :
    cgRobustLp f p≤cgRobustLp f r := by
  let c := (Fintype.card Y : ℝ)
  have cp : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have rp : 0<r := pp.trans_le pr
  have H := Real.arith_mean_le_rpow_mean (Finset.univ : Finset Y)
    (fun _ => c⁻¹) (fun i => |f i|^p)
    (fun _ _ => (inv_pos.mpr cp).le)
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ cp.ne')
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    ((le_div_iff₀ pp).mpr (by simpa using pr))
  simp_rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ pp.ne', ← Finset.mul_sum] at H
  change cgRobustAvg (fun i => |f i|^p) ≤ (cgRobustAvg (fun i => |f i|^r))^(1/(r/p)) at H
  unfold cgRobustLp
  apply (Real.rpow_le_rpow (cg_robust_avg_abs_power_nonneg f p) H (by positivity)).trans_eq
  rw [← Real.rpow_mul (cg_robust_avg_abs_power_nonneg f r)]
  congr 1
  field_simp [pp.ne',rp.ne']

theorem cg_robust_lp_power {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) (pp : 0<p) :
    (cgRobustLp f p)^p = cgRobustAvg (fun i => |f i|^p) := by
  unfold cgRobustLp
  rw [← Real.rpow_mul (cg_robust_avg_abs_power_nonneg f p),one_div_mul_cancel pp.ne',Real.rpow_one]

set_option maxHeartbeats 1300000 in
/-- A finite family covers a nonnegative function pointwise. Its moment
cost is a cardinality factor rather than a union over independent events. -/
theorem cg_robust_lp_finite_cover {Y I : Type*} [Fintype Y]
    (S : Finset I) (f : Y → ℝ) (g : I → Y → ℝ)
    (p K B : ℝ) (pp : 0<p) (K0 : 0≤K) (B0 : 0≤B)
    (f0 : ∀ i,0≤f i) (g0 : ∀ j ∈ S,∀ i,0≤g j i)
    (cover : ∀ i,∃ j ∈ S, f i≤K*g j i)
    (dir : ∀ j ∈ S,cgRobustLp (g j) p≤B) :
    cgRobustLp f p ≤ K*((S.card:ℝ)^(1/p))*B := by
  classical
  have H (i : Y) : |f i|^p ≤ K^p*∑ j ∈ S,|g j i|^p := by
    obtain ⟨j,hj,E⟩ := cover i
    have H := Real.rpow_le_rpow (f0 i) E pp.le
    rw [Real.mul_rpow K0 (g0 j hj i)] at H
    rw [abs_of_nonneg (f0 i)]
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg K0 _)
    rw [← abs_of_nonneg (g0 j hj i)]
    exact Finset.single_le_sum (f:=fun k => |g k i|^p)
      (fun k _ => Real.rpow_nonneg (abs_nonneg _) _) hj
  have A := cg_robust_avg_mono H
  rw [cg_robust_avg_const_mul,cg_robust_avg_sum] at A
  have T (j : I) (hj : j ∈ S) : cgRobustAvg (fun i => |g j i|^p)≤B^p := by
    rw [← cg_robust_lp_power _ _ pp]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (cg_robust_avg_abs_power_nonneg (g j) p) _)
      (dir j hj) pp.le
  have R := A.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum T) (Real.rpow_nonneg K0 _))
  simp only [Finset.sum_const,nsmul_eq_mul] at R
  have RHS : K^p * ((S.card:ℝ)*B^p) = (K*((S.card:ℝ)^(1/p))*B)^p := by
    rw [Real.mul_rpow (by positivity) B0,Real.mul_rpow K0 (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _),one_div_mul_cancel pp.ne',Real.rpow_one,mul_assoc]
  rw [RHS] at R
  unfold cgRobustLp
  apply (Real.rpow_le_rpow (cg_robust_avg_abs_power_nonneg f p) R (by positivity)).trans_eq
  rw [← Real.rpow_mul (by positivity : 0≤K*((S.card:ℝ)^(1/p))*B),
    mul_one_div_cancel pp.ne',Real.rpow_one]

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Deterministic maximum-case ceiling. It supplies the native bound when
p ≥ N n, and is also a check against blowups in concentration arguments. -/
theorem cg_robust_batch_G_pointwise {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2)
    (p : Equiv.Perm (Fin (N*n))) : gH v h p ≤ ‖h‖ := by
  let x k := inner ℝ h (v k)
  let a := (N:ℝ)*(n:ℝ)
  have ap : 0 < a := mul_pos (by exact_mod_cast Np) (by exact_mod_cast np)
  have A : (∑ i : Fin N, ∑ j : Fin n, |x (p (finProdFinEquiv (i,j)))|) =
      ∑ k,|x k| := by
    rw [← Finset.sum_product']
    change (∑ q : Fin N × Fin n, |x (p (finProdFinEquiv q))|) = _
    exact (finProdFinEquiv.sum_comp (fun j => |x (p j)|)).trans (Equiv.sum_comp p (fun j => |x j|))
  have C : ((∑ k,|x k|)/a)^2 ≤ ‖h‖^2 := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N*n)))
      (fun i => |x i|) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,mul_one,sq_abs] at H
    have K : (∑ k,x k^2)/a ≤ ‖h‖^2 := by
      simpa only [one_div, div_eq_inv_mul,mul_one,x,a] using cov
    have T : (∑ k,|x k|)^2 ≤ a^2*‖h‖^2 := by
      have B := (div_le_iff₀ ap).mp K
      exact H.trans (by dsimp [a] at *; nlinarith [mul_le_mul_of_nonneg_right B ap.le])
    rw [div_pow]
    exact (div_le_iff₀ (by positivity : 0<a^2)).mpr (by simpa [mul_comm] using T)
  have aver : (∑ k,|x k|)/a ≤ ‖h‖ := by
    have R : 0 ≤ (∑ k,|x k|)/a := by positivity
    nlinarith [norm_nonneg h]
  apply le_trans _ aver
  unfold gH
  calc
    _ ≤ (N:ℝ)⁻¹*(∑ i : Fin N, (n:ℝ)⁻¹*(∑ j : Fin n, |x (p (finProdFinEquiv (i,j)))|)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro i _
      unfold batchMean
      rw [real_inner_smul_right,inner_sum,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [← Finset.mul_sum,A]
      simp only [a,mul_inv,div_eq_inv_mul,mul_assoc]

/-- Trivial high-moment endpoint of the registered claim. The moderate real
p regime still requires permutation concentration. -/
theorem cg_robust_batch_G_Lp_cap {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (p : ℝ) (pp : 0 < p)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permLp (N*n) p (gH v h) ≤ ‖h‖ := by
  let X := Fin (N*n)
  have f0 (q : Equiv.Perm X) : 0 ≤ gH v h q := by unfold gH; positivity
  have large (q : Equiv.Perm X) : |gH v h q|^p ≤ ‖h‖^p := by
    rw [abs_of_nonneg (f0 q)]
    exact Real.rpow_le_rpow (f0 q) (cg_robust_batch_G_pointwise Np np v h cov q) pp.le
  have V := cg_robust_perm_avg_mono (fun q : Equiv.Perm X => |gH v h q|^p) (fun _ => ‖h‖^p) large
  have card : (Fintype.card (Equiv.Perm X) : ℝ) ≠ 0 := by
    exact_mod_cast ((Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩).ne')
  have A : cgRobustPermAverage (fun _ : Equiv.Perm X => ‖h‖^p) = ‖h‖^p := by
    simp [cgRobustPermAverage,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ card]
  rw [A] at V
  have Z : 0 ≤ cgRobustPermAverage (fun q : Equiv.Perm X => |gH v h q|^p) := by
    unfold cgRobustPermAverage
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  change (cgRobustPermAverage (fun q : Equiv.Perm X => |gH v h q|^p))^(1/p) ≤ ‖h‖
  calc
    _ ≤ (‖h‖^p)^(1/p) := Real.rpow_le_rpow Z V (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (norm_nonneg _), one_div,mul_inv_cancel₀ pp.ne',Real.rpow_one]

end CondGeoVerif.Supplement

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

open Finset DoubleCorrRME Set Metric
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_gH_nonneg {N n d : ℕ} (v : Fin (N*n) → Vec d) (h : Vec d)
    (p : Equiv.Perm (Fin (N*n))) : 0≤gH v h p := by
  unfold gH
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem cg_robust_gH_smul {N n d : ℕ} (v : Fin (N*n) → Vec d) (t : ℝ) (h : Vec d)
    (p : Equiv.Perm (Fin (N*n))) : gH v (t • h) p = |t| * gH v h p := by
  unfold gH
  simp_rw [real_inner_smul_left,abs_mul,← Finset.mul_sum]
  ring

theorem cg_robust_gH_add {N n d : ℕ} (v : Fin (N*n) → Vec d) (h k : Vec d)
    (p : Equiv.Perm (Fin (N*n))) :
    gH v (h+k) p ≤ gH v h p + gH v k p := by
  unfold gH
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  rw [inner_add_left]
  exact abs_add_le _ _

noncomputable def cgRobustDirSup {N n d : ℕ} (v : Fin (N*n) → Vec d)
    (p : Equiv.Perm (Fin (N*n))) :=
  ⨆ u : Metric.sphere (0 : Vec d) 1, gH v (u : Vec d) p

theorem cg_robust_unit_norm_sphere {d : ℕ} :
    ∀ x : Vec d, x ∈ Metric.sphere (0:Vec d) 1 ↔ ‖x‖ = 1 :=
  fun x => by simp [Metric.mem_sphere,dist_zero_right]

theorem cg_robust_nonempty_sphere (d : ℕ) (D : 0<d) :
    (Metric.sphere (0 : Vec d) 1).Nonempty := by
  let i : Fin d := ⟨0,D⟩
  exact ⟨EuclideanSpace.single i (1:ℝ),
    (cg_robust_unit_norm_sphere _).mpr (by simp)⟩

theorem cg_robust_gH_scaled_sup {N n d : ℕ} (v : Fin (N*n) → Vec d)
    (p : Equiv.Perm (Fin (N*n)))
    (upper : BddAbove (Set.range (fun u : Metric.sphere (0:Vec d) 1 =>
      gH v (u:Vec d) p))) (h : Vec d) :
    gH v h p ≤ ‖h‖*cgRobustDirSup v p := by
  by_cases Z : h=0
  · subst h
    simp [gH]
  have H : 0<‖h‖ := norm_pos_iff.mpr Z
  let u := ‖h‖⁻¹ • h
  have U : ‖u‖=1 := by
    rw [show u=‖h‖⁻¹ • h from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr H.le),inv_mul_cancel₀ H.ne']
  have le : gH v u p≤cgRobustDirSup v p :=
    le_ciSup upper ⟨u,(cg_robust_unit_norm_sphere _).mpr U⟩
  have E : h= ‖h‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ H.ne',one_smul]
  conv_lhs => rw [E, cg_robust_gH_smul,abs_of_nonneg (norm_nonneg h)]
  exact mul_le_mul_of_nonneg_left le (norm_nonneg h)

set_option maxHeartbeats 1300000 in
theorem cg_robust_dir_sup_net {N n d : ℕ} (Np : 0<N) (np : 0<n) (dp : 0<d)
    (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d,(1/((N:ℝ)*n))*(∑ k,(inner ℝ u (v k))^2)≤‖u‖^2) :
    ∃ S : Finset (Vec d), (↑S : Set (Vec d))⊆Metric.sphere 0 1 ∧ (S.card:ℝ)≤5^d ∧
      (∀ p,0≤cgRobustDirSup v p) ∧ (∀ p, ∃ z ∈ S, cgRobustDirSup v p≤2*gH v z p) := by
  classical
  let A := Metric.sphere (0 : Vec d) 1
  have NE : A.Nonempty := cg_robust_nonempty_sphere d dp
  letI : Nonempty A := NE.to_subtype
  obtain ⟨S,hS,hnet,hcard⟩ := cg_internal_net_of_bounded (A:=A) (R:=1) (r:=1/4) (by norm_num)
    (by norm_num) (fun u hu => ((cg_robust_unit_norm_sphere u).mp hu).le)
  have hc : (S.card:ℝ)≤5^d := by
    norm_num [finrank_euclideanSpace_fin] at hcard
    exact hcard
  have SN : S.Nonempty := by
    obtain ⟨u,hu⟩ := NE
    obtain ⟨z,hz,_⟩ := hnet u hu
    exact ⟨z,hz⟩
  have upper (p : Equiv.Perm (Fin (N*n))) :
      BddAbove (Set.range (fun u : A => gH v (u:Vec d) p)) := by
    refine ⟨1,?_⟩
    rintro a ⟨u,rfl⟩
    exact (cg_robust_batch_G_pointwise Np np v u (cov u) p).trans
      ((cg_robust_unit_norm_sphere _).mp u.property).le
  have nonneg (p : Equiv.Perm (Fin (N*n))) : 0≤cgRobustDirSup v p := by
    obtain ⟨u,hu⟩ := NE
    exact (cg_robust_gH_nonneg v u p).trans (le_ciSup (upper p) (⟨u,hu⟩ : A))
  refine ⟨S,hS,hc,nonneg,?_⟩
  intro p
  obtain ⟨z,hz,H⟩ := S.exists_max_image (fun u => gH v u p) SN
  refine ⟨z,hz,?_⟩
  have C : cgRobustDirSup v p ≤ gH v z p + (1/2:ℝ)*cgRobustDirSup v p := by
    apply ciSup_le
    intro u
    obtain ⟨w,hw,E⟩ := hnet u u.property
    have D : ‖(u:Vec d)-w‖ ≤ 1/2 := by rw [dist_eq_norm] at E; nlinarith
    have T := cg_robust_gH_add v w ((u:Vec d)-w) p
    have Q : w+((u:Vec d)-w)=u := by abel
    rw [Q] at T
    exact T.trans (add_le_add (H w hw) ((cg_robust_gH_scaled_sup v p (upper p) _).trans
      (mul_le_mul_of_nonneg_right D (nonneg p))))
  linarith

end CondGeoVerif.Supplement

open Finset DoubleCorrRME Set Metric
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Claim 4.7: fixed-direction concentration yields uniform directional
concentration. The finite net costs only its logarithmic cardinality. -/
theorem cg_robust_doublecorr_47 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d → ∀ v : Fin (N * n) → Vec d,
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ ‖u‖ ^ 2) →
        ∀ p : ℝ, 2 ≤ p →
          permLp (N * n) p (fun π => ⨆ u : Metric.sphere (0 : Vec d) 1, gH v (u : Vec d) π) ≤
            C * (1 / Real.sqrt n + Real.sqrt (((d : ℝ) + p) / ((N : ℝ) * n))) := by
  obtain ⟨C,Cp,fixed⟩ := cg_robust_doublecorr_46
  refine ⟨10*C,by positivity,?_⟩
  intro N n d Np np dp v center cov p hp
  set r := (d:ℝ)+p
  have P : 0<p := by linarith
  have pr : p≤r := by dsimp [r]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have rp : 0<r := P.trans_le pr
  let B := C*(1/Real.sqrt (n:ℝ)+Real.sqrt (r/((N:ℝ)*n)))
  have B0 : 0≤B := by dsimp [B]; positivity
  obtain ⟨S,sub,card,f0,cover⟩ := cg_robust_dir_sup_net (show 0<N by omega)
    (show 0<n by omega) (show 0<d by omega) v cov
  have dir (i : Vec d) (hi : i ∈ S) : cgRobustLp (gH v i) r≤B := by
    have H := fixed N n d Np np v center cov i r (hp.trans pr)
    have U : ‖i‖=1 := (cg_robust_unit_norm_sphere i).mp (sub hi)
    change permLp (N*n) r (gH v i) ≤ B
    simpa only [B,U,one_mul] using H
  have main := cg_robust_lp_finite_cover S (cgRobustDirSup v) (gH v) r 2 B rp (by norm_num)
    B0 f0 (fun i _ => cg_robust_gH_nonneg v i) cover dir
  have powcard : ((S.card:ℝ)^(1/r))≤5 := by
    have D : (d:ℝ)≤r := by dsimp [r]; linarith
    have upper : (S.card:ℝ)≤(5:ℝ)^r := card.trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) D)
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) upper (by positivity)).trans_eq
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤5),mul_one_div_cancel rp.ne',Real.rpow_one]
  change cgRobustLp (cgRobustDirSup v) p≤_
  apply (cg_robust_lp_mono_exponent _ p r P pr).trans
  apply main.trans
  calc
    _ ≤ 2*5*B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left powcard (by norm_num)) B0
    _ = _ := by dsimp [B]; ring

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_finite_fraction_tail_of_lp {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (r B q : ℝ)
    (rp : 0 < r) (B0 : 0 ≤ B) (qp : 0 < q)
    (lp : (((Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r) ^ (1 / r)) ≤ B)
    (hq : 1 ≤ q * Real.exp r) :
    1 - q ≤ ((Finset.univ.filter fun i => f i ≤ Real.exp 1 * B).card : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  let T := Real.exp 1 * B
  let bad := Finset.univ.filter fun i => T < f i
  let good := Finset.univ.filter fun i => f i ≤ T
  have K : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have S0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r := by positivity
  have lp' : (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r ≤ B ^ r := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg S0 _) lp rp.le
    rw [← Real.rpow_mul S0, one_div_mul_cancel rp.ne', Real.rpow_one] at H
    exact H
  have sumB : ∑ i, |f i| ^ r ≤ (Fintype.card ι : ℝ) * B ^ r := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (div_le_iff₀ K).mp
      (show (∑ i, |f i| ^ r) / (Fintype.card ι : ℝ) ≤ B ^ r by
        simpa [div_eq_mul_inv, mul_comm] using lp')
  have ct : (good.card : ℝ) + (bad.card : ℝ) = Fintype.card ι := by
    exact_mod_cast (show good.card + bad.card = Fintype.card ι by
      simpa only [good,bad,not_le,card_univ] using
        (Finset.card_filter_add_card_filter_not (s:= (Finset.univ : Finset ι)) (fun i => f i ≤ T)))
  have bc : (bad.card : ℝ) ≤ q * Fintype.card ι := by
    by_cases hz : B = 0
    · have bs : bad = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hpos : 0 < f i := by
          simpa [bad,T,hz] using hi
        have hf : 0 < |f i| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _
        have L : |f i| ^ r ≤ ∑ j : ι, |f j| ^ r :=
          Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ _)
        have U : ∑ j : ι, |f j| ^ r ≤ 0 := by
          simpa [hz, Real.zero_rpow rp.ne'] using sumB
        linarith
      rw [bs,Finset.card_empty,Nat.cast_zero]; positivity
    · have Bp : 0 < B := lt_of_le_of_ne B0 (Ne.symm hz)
      have Tp : 0 < T := by dsimp [T]; positivity
      have count : (bad.card : ℝ) * T ^ r ≤ ∑ i, |f i| ^ r := by
        calc
          _ = ∑ _i ∈ bad, T ^ r := by simp
          _ ≤ ∑ i ∈ bad, |f i| ^ r := by
            apply Finset.sum_le_sum
            intro i hi
            have h : T < f i := (Finset.mem_filter.mp hi).2
            exact Real.rpow_le_rpow Tp.le (h.le.trans (le_abs_self _)) rp.le
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      have tpow : T ^ r = Real.exp r * B ^ r := by
        rw [show T = Real.exp 1 * B by rfl,Real.mul_rpow (Real.exp_pos _).le B0,
            ← Real.exp_mul,one_mul]
      rw [tpow,← mul_assoc] at count
      have M : (bad.card : ℝ) * Real.exp r ≤ Fintype.card ι :=
        le_of_mul_le_mul_right (count.trans sumB) (Real.rpow_pos_of_pos Bp r)
      apply le_of_mul_le_mul_right _ (Real.exp_pos r)
      calc
        _ ≤ (Fintype.card ι : ℝ) := M
        _ = (Fintype.card ι : ℝ) * 1 := by ring
        _ ≤ (Fintype.card ι : ℝ) * (q * Real.exp r) := mul_le_mul_of_nonneg_left hq K.le
        _ = _ := by ring
  change _ ≤ (good.card : ℝ) / (Fintype.card ι : ℝ)
  rw [le_div_iff₀ K]
  linarith [ct,bc]


end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg45_robust_batch_smul {N n d : ℕ} (a : ℝ)
    (v : Fin (N*n) → Vec d) (p : Equiv.Perm (Fin (N*n))) (i : Fin N) :
    batchMean (fun j => a • v j) p i = a • batchMean v p i := by
  simp only [batchMean, ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

theorem cg45_robust_gH_smul {N n d : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (v : Fin (N*n) → Vec d) (u : Vec d) (p : Equiv.Perm (Fin (N*n))) :
    gH (fun j => a • v j) u p = a * gH v u p := by
  simp only [gH,cg45_robust_batch_smul,real_inner_smul_right,
    abs_mul,abs_of_nonneg ha,← Finset.mul_sum]
  ring

theorem cg45_robust_cov_normalize {N n d : ℕ} (κ : ℝ) (kp : 0 < κ)
    (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2 ≤ κ*‖u‖^2)
    (u : Vec d) :
    (1/((N:ℝ)*n))*∑ k,(inner ℝ u ((Real.sqrt κ)⁻¹ • v k))^2 ≤ ‖u‖^2 := by
  have K : 0 < Real.sqrt κ := Real.sqrt_pos.2 kp
  simp only [real_inner_smul_right,mul_pow,← Finset.mul_sum]
  have A := mul_le_mul_of_nonneg_left (cov u) (sq_nonneg ((Real.sqrt κ)⁻¹))
  have E : ((Real.sqrt κ)⁻¹)^2*κ = 1 := by
    rw [inv_pow,Real.sq_sqrt kp.le,inv_mul_cancel₀ kp.ne']
  calc
    _ = ((Real.sqrt κ)⁻¹)^2 * ((1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2) := by ring
    _ ≤ _ := A.trans_eq (by rw [← mul_assoc,E,one_mul])

theorem cg45_robust_gH_zero_of_nonpos_cov {N n d : ℕ} (N0 : 0 < N) (n0 : 0 < n)
    (κ : ℝ) (kn : κ ≤ 0) (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2 ≤ κ*‖u‖^2)
    (u : Vec d) (p : Equiv.Perm (Fin (N*n))) : gH v u p = 0 := by
  have P : 0 < (N:ℝ)*n := mul_pos (by exact_mod_cast N0) (by exact_mod_cast n0)
  have S : ∑ k,(inner ℝ u (v k))^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (one_div_pos.mpr P)
    simpa using (cov u).trans (mul_nonpos_of_nonpos_of_nonneg kn (sq_nonneg _))
  have Z (k : Fin (N*n)) : inner ℝ u (v k) = 0 := by
    have H : (inner ℝ u (v k))^2 ≤ ∑ j,(inner ℝ u (v j))^2 :=
      single_le_sum (fun j _ => sq_nonneg (inner ℝ u (v j))) (mem_univ k)
    nlinarith [H.trans S]
  simp [gH,batchMean,real_inner_smul_right,inner_sum,Z]

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
open Classical in
theorem cg_robust_doublecorr_45 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ (κ : ℝ) (v : Fin (N * n) → Vec d),
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ κ * ‖u‖ ^ 2) →
        ∀ q : ℝ, 0 < q → q < 1 →
          1 - q ≤
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (N * n)) =>
                ∀ u : Vec d, ‖u‖ = 1 →
                  ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (batchMean v π i)| ≤
                    C * (Real.sqrt κ * (1 / Real.sqrt n +
                      Real.sqrt (((d : ℝ) + Real.log (1 / q)) / ((N : ℝ) * n))))).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (N * n))) : ℝ) := by
  classical
  obtain ⟨C,Cp,H⟩ := cg_robust_doublecorr_47
  refine ⟨2 * Real.exp 1 * C, by positivity, ?_⟩
  intro N n d Np np κ v center cov q qp qlt
  let I := Equiv.Perm (Fin (N*n))
  have N0 : 0 < N := by omega
  have n0 : 0 < n := by omega
  have M : 0 < (N:ℝ)*n := mul_pos (by exact_mod_cast N0) (by exact_mod_cast n0)
  have K : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let l := Real.log (1/q)
  have oneQ : 1 ≤ 1/q := by
    apply (le_div_iff₀ qp).2
    simpa using qlt.le
  have l0 : 0 ≤ l := Real.log_nonneg oneQ
  let W := 1/Real.sqrt (n:ℝ)+Real.sqrt (((d:ℝ)+l)/((N:ℝ)*n))
  have W0 : 0 ≤ W := by dsimp [W]; positivity
  let cap := (2 * Real.exp 1 * C) * (Real.sqrt κ * W)
  let Good := (Finset.univ : Finset I).filter fun π => ∀ u : Vec d, ‖u‖ = 1 → gH v u π ≤ cap
  change _ ≤ (Good.card : ℝ) / _
  have full (h : ∀ (π : I) (u : Vec d), ‖u‖ = 1 → gH v u π ≤ cap) :
      1-q ≤ (Good.card : ℝ) / (Fintype.card I : ℝ) := by
    have e : Good = Finset.univ := by
      ext π
      simp only [Good,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact h π
    rw [e,card_univ,div_self K.ne']; linarith
  by_cases dz : d = 0
  · apply full
    subst d
    intro π u hu
    have Z : u = 0 := by ext i; exact Fin.elim0 i
    simp [Z] at hu
  by_cases kp : 0 < κ
  · have dp : 1 ≤ d := by omega
    let a := Real.sqrt κ
    have ap : 0 < a := Real.sqrt_pos.2 kp
    let w : Fin (N*n) → Vec d := fun k => a⁻¹ • v k
    have wc : ∑ k,w k = 0 := by simp [w,← Finset.smul_sum,center]
    have wcv : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (w k))^2 ≤ ‖u‖^2 :=
      cg45_robust_cov_normalize κ kp v cov
    let r := 2+l
    have rp : 0 < r := by dsimp [r]; linarith
    have r2 : 2 ≤ r := by dsimp [r]; linarith
    have er : 1 ≤ q * Real.exp r := by
      have E : Real.exp l = 1/q := Real.exp_log (one_div_pos.mpr qp)
      dsimp [r]
      rw [Real.exp_add,E]
      have e : q * (Real.exp 2 * (1/q)) = Real.exp 2 := by field_simp
      rw [e]
      exact Real.one_le_exp (by norm_num)
    let B := C * (1/Real.sqrt (n:ℝ)+Real.sqrt (((d:ℝ)+r)/((N:ℝ)*n)))
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    have Bd : B ≤ 2*C*W := by
      have D : 1 ≤ (d:ℝ) := by exact_mod_cast dp
      have Wd : ((d:ℝ)+r)/((N:ℝ)*n) ≤ 4*(((d:ℝ)+l)/((N:ℝ)*n)) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ M.le
        dsimp [r]; linarith
      have E := Real.sqrt_le_sqrt Wd
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ) = 2 by
         rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at E
      dsimp [B,W]
      have X : 0 ≤ 1/Real.sqrt (n:ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left E Cp.le, mul_nonneg Cp.le X]
    let f : I → ℝ := cgRobustDirSup w
    have L := H N n d Np np dp w wc wcv r r2
    change (((Fintype.card I : ℝ)⁻¹ * ∑ i, |f i| ^ r) ^ (1 / r)) ≤ B at L
    have Mark := cg_finite_fraction_tail_of_lp f r B q rp B0 qp L er
    obtain ⟨S,hS,hcard,f0,cover⟩ := cg_robust_dir_sup_net N0 n0 (by omega) w wcv
    let Small := (Finset.univ : Finset I).filter fun π => f π ≤ Real.exp 1 * B
    have inkl : Small ⊆ Good := by
      intro π hπ
      have h := (mem_filter.mp hπ).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro u hu
      have uS := (cg_robust_unit_norm_sphere u).mpr hu
      have upper : BddAbove (Set.range (fun z : Metric.sphere (0 : Vec d) 1 => gH w (z : Vec d) π)) := by
        refine ⟨1,?_⟩
        rintro z ⟨b,rfl⟩
        exact (cg_robust_batch_G_pointwise N0 n0 w b (wcv b) π).trans
          ((cg_robust_unit_norm_sphere _).mp b.property).le
      have U : gH w u π ≤ f π := le_ciSup upper ⟨u,uS⟩
      have V : (fun k => a • w k) = v := by
        funext k
        simp [w,smul_smul,mul_inv_cancel₀ ap.ne']
      rw [← V, cg45_robust_gH_smul a ap.le]
      have T := mul_le_mul_of_nonneg_left (U.trans h) ap.le
      apply T.trans
      dsimp [cap]
      calc
        _ ≤ a * (Real.exp 1 * (2*C*W)) := by gcongr
        _ = _ := by dsimp [a]; ring
    exact Mark.trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card inkl) K.le)
  · apply full
    intro π u hu
    rw [cg45_robust_gH_zero_of_nonpos_cov N0 n0 κ (le_of_not_gt kp) v cov]
    dsimp [cap]; positivity

end CondGeoVerif.Supplement

open DoubleCorrRME

open Classical in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ (κ : ℝ) (v : Fin (N * n) → Vec d),
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ κ * ‖u‖ ^ 2) →
        ∀ q : ℝ, 0 < q → q < 1 →
          1 - q ≤
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (N * n)) =>
                ∀ u : Vec d, ‖u‖ = 1 →
                  ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (batchMean v π i)| ≤
                    C * (Real.sqrt κ * (1 / Real.sqrt n +
                      Real.sqrt (((d : ℝ) + Real.log (1 / q)) / ((N : ℝ) * n))))).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (N * n))) : ℝ) := by
  exact CondGeoVerif.Supplement.cg_robust_doublecorr_45

#print axioms solution
