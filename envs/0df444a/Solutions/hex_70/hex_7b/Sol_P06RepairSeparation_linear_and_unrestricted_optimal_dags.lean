-- Prove2me | solution 1 for P06RepairSeparation.linear_and_unrestricted_optimal_dags
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:01:46.656654+00:00
-- url     : https://prove2.me/submissions/494b03a8-6d57-4df3-a85f-49e1e8330284

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Definitions.hex_13.hex_d3.Def_P06BooleanLift
import Definitions.hex_0f.hex_1a.Def_P06_RepairCircuitBundle

open scoped BigOperators
open MvPolynomial

namespace P06RepairSeparation

open Definitions.Def_P06BooleanLift

variable {n : ℕ}

universe u

noncomputable section

private theorem add_self_poly {α : Type*} (p : Poly α) : p + p = 0 := by
  have htwo : (2 : Poly α) = 0 := by
    change (MvPolynomial.C (2 : K) : Poly α) = 0
    have htwoK : (2 : K) = 0 := by decide
    rw [htwoK]
    simp
  calc
    p + p = (2 : Poly α) * p := by ring
    _ = 0 := by rw [htwo]; simp

def allExponents (k : ℕ) : Vars n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ : Vars n => k)

private theorem prod_X_pow_all (k : ℕ) :
    (∏ i : Vars n, (X i : Poly (Vars n)) ^ k) =
      monomial (allExponents (n := n) k) (1 : K) := by
  rw [MvPolynomial.prod_X_pow]
  apply congrArg (fun e : Vars n →₀ ℕ => monomial e (1 : K))
  ext i
  simp [allExponents]

private theorem prod_X_all :
    (∏ i : Vars n, (X i : Poly (Vars n))) =
      monomial (allExponents (n := n) 1) (1 : K) := by
  simpa using (prod_X_pow_all (n := n) 1)

theorem target_totalDegree (hn : 1 ≤ n) :
    (target n).totalDegree = 2 * n := by
  rw [target, prod_X_pow_all (n := n) 2, prod_X_all (n := n)]
  have hlow : (monomial (allExponents (n := n) 1) (1 : K) : Poly (Vars n)).totalDegree = n := by
    rw [totalDegree_monomial]
    · simp [allExponents, Finsupp.sum_fintype]
    · exact one_ne_zero
  have hhigh : (monomial (allExponents (n := n) 2) (1 : K) : Poly (Vars n)).totalDegree = 2 * n := by
    rw [totalDegree_monomial]
    · simp [allExponents, Finsupp.sum_fintype]
      omega
    · exact one_ne_zero
  rw [totalDegree_add_eq_left_of_totalDegree_lt]
  · exact hhigh
  · rw [hlow, hhigh]
    omega

private theorem totalDegree_aeval_monomial_le
    (f : SourceVars n → Poly (Vars n)) (e : SourceVars n →₀ ℕ) (c : K)
    (hf : ∀ v, (f v).totalDegree ≤ 2) :
    (MvPolynomial.aeval f (monomial e c)).totalDegree ≤
      2 * (monomial e c : Poly (SourceVars n)).totalDegree := by
  by_cases hc : c = 0
  · simp [hc]
  rw [MvPolynomial.aeval_monomial]
  rw [totalDegree_monomial _ hc]
  calc
    (C c * ∏ v ∈ e.support, f v ^ e v).totalDegree ≤
        (C c).totalDegree + (∏ v ∈ e.support, f v ^ e v).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 0 + ∑ v ∈ e.support, (f v ^ e v).totalDegree := by
      simp only [totalDegree_C, zero_add]
      exact totalDegree_finsetProd e.support (fun v => f v ^ e v)
    _ ≤ ∑ v ∈ e.support, e v * 2 := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro v hv
      calc
        (f v ^ e v).totalDegree ≤ e v * (f v).totalDegree := totalDegree_pow _ _
        _ ≤ e v * 2 := Nat.mul_le_mul_left _ (hf v)
    _ = 2 * e.sum (fun _ k => k) := by
      have hsupport : (∑ v ∈ e.support, e v) = ∑ v : SourceVars n, e v := by
        apply Finset.sum_subset (Finset.subset_univ e.support)
        intro v hv hnot
        have hz : e v = 0 := by
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.mpr hne)
        exact hz
      have hsum : (∑ v ∈ e.support, e v) = e.sum (fun _ k => k) := by
        rw [hsupport, e.sum_fintype (fun _ k => k) (fun _ => rfl)]
      calc
        (∑ v ∈ e.support, e v * 2) =
            (∑ v ∈ e.support, e v) * 2 := by rw [← Finset.sum_mul]
        _ = 2 * e.sum (fun _ k => k) := by rw [hsum]; ring

private theorem totalDegree_aeval_le
    (f : SourceVars n → Poly (Vars n)) (p : Poly (SourceVars n))
    (hf : ∀ v, (f v).totalDegree ≤ 2) :
    (MvPolynomial.aeval f p).totalDegree ≤ 2 * p.totalDegree := by
  classical
  have hsum :
      MvPolynomial.aeval f p =
        ∑ e ∈ p.support, MvPolynomial.aeval f (monomial e (coeff e p)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  calc
    (∑ e ∈ p.support, MvPolynomial.aeval f (monomial e (coeff e p))).totalDegree ≤
        p.support.sup (fun e => (MvPolynomial.aeval f (monomial e (coeff e p))).totalDegree) := by
      apply totalDegree_finsetSum_le
      intro e he
      exact Finset.le_sup (f := fun e =>
        (MvPolynomial.aeval f (monomial e (coeff e p))).totalDegree) he
    _ ≤ 2 * p.totalDegree := by
      apply Finset.sup_le
      intro e he
      calc
        (MvPolynomial.aeval f (monomial e (coeff e p))).totalDegree ≤
            2 * (monomial e (coeff e p) : Poly (SourceVars n)).totalDegree :=
          totalDegree_aeval_monomial_le f e (coeff e p) hf
        _ ≤ 2 * p.totalDegree := by
          apply Nat.mul_le_mul_left
          rw [totalDegree_monomial _ (MvPolynomial.mem_support_iff.mp he)]
          exact MvPolynomial.le_totalDegree he

private theorem booleanMap_degree_le (v : SourceVars n) :
    (booleanMap v).totalDegree ≤ 2 := by
  cases v with
  | inl i => simp [booleanMap]
  | inr i =>
      calc
        (X i ^ 2 + X i : Poly (Vars n)).totalDegree ≤
            max (X i ^ 2 : Poly (Vars n)).totalDegree (X i).totalDegree :=
          totalDegree_add _ _
        _ = 2 := by simp

private theorem repair_evaluation_degree_le (S : Poly (SourceVars n)) :
    (MvPolynomial.aeval booleanMap S).totalDegree ≤ 2 * S.totalDegree :=
  totalDegree_aeval_le booleanMap S booleanMap_degree_le

private theorem any_repair_source_degree_lower (hn : 1 ≤ n) (S : Poly (SourceVars n))
    (hS : IsCertificate (target n) S) : n ≤ S.totalDegree := by
  have hdegree := repair_evaluation_degree_le S
  have hEval : MvPolynomial.aeval booleanMap S = target n := hS.2
  rw [hEval, target_totalDegree hn] at hdegree
  omega

def transitionProduct (k : ℕ) : Poly (Vars n) :=
  ∏ j : Vars n, if j.val < k then (X j : Poly (Vars n)) ^ 2 else X j

def telescopingCoefficient (i : Vars n) : Poly (Vars n) :=
  ∏ j ∈ (Finset.univ.erase i),
    if j.val < i.val then (X j : Poly (Vars n)) ^ 2 else X j

def telescopingRepairSource : Poly (SourceVars n) :=
  slotLinearSource telescopingCoefficient

private theorem transitionProduct_step (i : Vars n) :
    transitionProduct i.val + transitionProduct (i.val + 1) =
      ((X i : Poly (Vars n)) ^ 2 + X i) * telescopingCoefficient i := by
  classical
  let f₀ : Vars n → Poly (Vars n) :=
    fun j => if j.val < i.val then (X j : Poly (Vars n)) ^ 2 else X j
  let f₁ : Vars n → Poly (Vars n) :=
    fun j => if j.val < i.val + 1 then (X j : Poly (Vars n)) ^ 2 else X j
  have h₀ : transitionProduct i.val =
      telescopingCoefficient i * X i := by
    unfold transitionProduct telescopingCoefficient
    rw [← Finset.prod_erase_mul (Finset.univ : Finset (Vars n)) f₀ (Finset.mem_univ i)]
    simp [f₀]
  have h₁ : transitionProduct (i.val + 1) =
      telescopingCoefficient i * X i ^ 2 := by
    unfold transitionProduct telescopingCoefficient
    rw [← Finset.prod_erase_mul (Finset.univ : Finset (Vars n)) f₁ (Finset.mem_univ i)]
    have hprod :
        (∏ j ∈ (Finset.univ.erase i), f₁ j) =
          ∏ j ∈ (Finset.univ.erase i), f₀ j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hval : j.val ≠ i.val := by
        intro h
        exact hji (Fin.ext h)
      by_cases hjlt : j.val < i.val
      · have hsucc : j.val < i.val + 1 := by omega
        simp only [f₀, f₁, if_pos hsucc, if_pos hjlt]
      · have hsucc : ¬ j.val < i.val + 1 := by omega
        simp only [f₀, f₁, if_neg hsucc, if_neg hjlt]
    rw [hprod]
    simp [f₀, f₁]
  rw [h₀, h₁]
  ring

private theorem sum_adjacent_fin (T : ℕ → Poly (Vars n)) (m : ℕ) :
    (∑ i : Fin m, (T i + T (i + 1))) = T 0 + T m := by
  induction m with
  | zero => exact (add_self_poly (T 0)).symm
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      calc
        (T 0 + T m) + (T m + T (m + 1)) =
            T 0 + (T m + T m) + T (m + 1) := by ring
        _ = T 0 + T (m + 1) := by rw [add_self_poly]; simp



def slotTermExponent (i : Vars n) (e : Vars n →₀ ℕ) : SourceVars n →₀ ℕ :=
  Finsupp.single (Sum.inr i) 1 + e.mapDomain Sum.inl

theorem coeff_slotLinearSource (H : Vars n → Poly (Vars n))
    (i : Vars n) (e : Vars n →₀ ℕ) :
    coeff (slotTermExponent i e) (slotLinearSource H) = coeff e (H i) := by
  classical
  unfold slotLinearSource
  rw [coeff_sum, Finset.sum_eq_single i]
  · rw [slotTermExponent, coeff_X_mul]
    exact coeff_rename_mapDomain Sum.inl Sum.inl_injective (H i) e
  · intro j hj hji
    rw [coeff_X_mul']
    have hnot : Sum.inr j ∉ (slotTermExponent i e).support := by
      rw [Finsupp.mem_support_iff]
      have hmap : Finsupp.mapDomain Sum.inl e (Sum.inr j) = 0 :=
        Finsupp.mapDomain_of_notMem_range e (Sum.inr j) (by simp)
      simp [slotTermExponent, hji, hmap]
    simp [hnot]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem slotTerm_mem_support (H : Vars n → Poly (Vars n))
    (i : Vars n) (e : Vars n →₀ ℕ) (he : e ∈ (H i).support) :
    slotTermExponent i e ∈ (slotLinearSource H).support := by
  rw [MvPolynomial.mem_support_iff]
  rw [coeff_slotLinearSource]
  exact MvPolynomial.mem_support_iff.mp he

theorem slotLinear_source_degree_lower
    (H : Vars n → Poly (Vars n)) (i : Vars n) (e : Vars n →₀ ℕ)
    (he : e ∈ (H i).support) :
    e.sum (fun _ k => k) + 1 ≤ (slotLinearSource H).totalDegree := by
  have hmem := slotTerm_mem_support H i e he
  have hdegree := MvPolynomial.le_totalDegree hmem
  let q := slotTermExponent i e
  have hsum : q.sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
    rw [q.sum_fintype (fun _ k => k) (fun _ => rfl)]
    rw [e.sum_fintype (fun _ k => k) (fun _ => rfl)]
    simp [q, slotTermExponent, Fintype.sum_sum_type,
      Finsupp.mapDomain_apply, Finsupp.mapDomain_of_notMem_range,
      Sum.inl_injective, Finsupp.single_apply]
  rw [hsum] at hdegree
  omega
theorem slotLinear_coefficient_degree_lower
    (H : Vars n → Poly (Vars n)) (i : Vars n) (hHi : H i ≠ 0) :
    (H i).totalDegree + 1 ≤ (slotLinearSource H).totalDegree := by
  have hne : (H i).support.Nonempty := MvPolynomial.support_nonempty.mpr hHi
  obtain ⟨e, he, hmax⟩ := (H i).support.exists_mem_eq_sup hne
    (fun e => e.sum (fun _ k => k))
  unfold totalDegree
  rw [hmax]
  exact slotLinear_source_degree_lower H i e he

theorem slotLinear_boolean_eval (H : Vars n → Poly (Vars n)) :
    MvPolynomial.aeval booleanMap (slotLinearSource H) =
      ∑ i : Vars n, ((X i : Poly (Vars n)) ^ 2 + X i) * H i := by
  classical
  unfold slotLinearSource
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [MvPolynomial.aeval_rename, MvPolynomial.aeval_X_left_apply, booleanMap]
theorem telescopingRepair_boolean :
    MvPolynomial.aeval booleanMap telescopingRepairSource = target n := by
  rw [show telescopingRepairSource = slotLinearSource telescopingCoefficient by rfl,
    slotLinear_boolean_eval]
  calc
    (∑ i : Vars n, ((X i : Poly (Vars n)) ^ 2 + X i) *
        telescopingCoefficient i) =
      ∑ i : Vars n, (transitionProduct i + transitionProduct (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (transitionProduct_step i).symm
    _ = transitionProduct 0 + transitionProduct n :=
      sum_adjacent_fin transitionProduct n
    _ = target n := by
      rw [add_comm]
      simp [target, transitionProduct]
theorem telescopingCoefficient_degree_le (hn : 1 ≤ n) (i : Vars n) :
    (telescopingCoefficient i).totalDegree ≤ 2 * n - 2 := by
  unfold telescopingCoefficient
  calc
    (∏ j ∈ Finset.univ.erase i,
        if j.val < i.val then (X j : Poly (Vars n)) ^ 2 else X j).totalDegree ≤
      ∑ j ∈ Finset.univ.erase i,
        (if j.val < i.val then (X j : Poly (Vars n)) ^ 2 else X j).totalDegree :=
      totalDegree_finsetProd (Finset.univ.erase i) _
    _ ≤ ∑ j ∈ Finset.univ.erase i, 2 := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs <;> simp
    _ = 2 * (Finset.univ.erase i).card := by simp [Finset.sum_const, Nat.mul_comm]
    _ = 2 * n - 2 := by
      have hcard : (Finset.univ.erase i : Finset (Vars n)).card = n - 1 := by
        simp
      rw [hcard]
      omega

theorem telescopingRepair_source_degree_le (hn : 1 ≤ n) :
    (telescopingRepairSource (n := n)).totalDegree ≤ 2 * n - 1 := by
  unfold telescopingRepairSource slotLinearSource
  apply totalDegree_finsetSum_le
  intro i hi
  calc
    ((X (Sum.inr i) : Poly (SourceVars n)) *
        MvPolynomial.rename Sum.inl (telescopingCoefficient i)).totalDegree ≤
      (X (Sum.inr i) : Poly (SourceVars n)).totalDegree +
        (MvPolynomial.rename Sum.inl (telescopingCoefficient i)).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 1 + (telescopingCoefficient i).totalDegree := by
      simpa using Nat.add_le_add_left
        (MvPolynomial.totalDegree_rename_le Sum.inl (telescopingCoefficient i)) 1
    _ ≤ 1 + (2 * n - 2) :=
      Nat.add_le_add_left (telescopingCoefficient_degree_le hn i) 1
    _ = 2 * n - 1 := by omega


theorem slotLinear_zero (H : Vars n → Poly (Vars n)) :
    MvPolynomial.aeval zeroMap (slotLinearSource H) = 0 := by
  simp [slotLinearSource, zeroMap, MvPolynomial.aeval_X]
theorem telescopingRepair_certificate :
    IsSlotLinearRepair (n := n) (telescopingCoefficient (n := n)) := by
  constructor
  · simpa [zeroMap, telescopingRepairSource] using
      slotLinear_zero (telescopingCoefficient (n := n))
  · simpa [booleanMap, telescopingRepairSource] using
      telescopingRepair_boolean (n := n)


theorem unrestricted_zero :
    MvPolynomial.aeval zeroMap (unrestrictedSource n) = 0 := by
  simp only [unrestrictedSource, zeroMap, map_add, map_prod, MvPolynomial.aeval_X,
    Sum.elim_inl, Sum.elim_inr]
  simp only [add_zero]
  exact add_self_poly _

private theorem add_left_bool (x : Poly (Vars n)) :
    x + (x ^ 2 + x) = x ^ 2 := by
  calc
    x + (x ^ 2 + x) = x + (x + x ^ 2) := by rw [add_comm (x ^ 2) x]
    _ = (x + x) + x ^ 2 := by rw [add_assoc]
    _ = x ^ 2 := by rw [add_self_poly, zero_add]

theorem unrestricted_boolean :
    MvPolynomial.aeval booleanMap (unrestrictedSource n) = target n := by
  simp only [unrestrictedSource, booleanMap, map_add, map_prod,
    MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact add_left_bool (X i)

theorem slotLinear_eval_degree_le (H : Vars n → Poly (Vars n)) :
    (MvPolynomial.aeval booleanMap (slotLinearSource H)).totalDegree ≤
      2 + Finset.univ.sup (fun i : Vars n => (H i).totalDegree) := by
  rw [slotLinear_boolean_eval]
  apply totalDegree_finsetSum_le
  intro i hi
  calc
    (((X i : Poly (Vars n)) ^ 2 + X i) * H i).totalDegree ≤
        ((X i ^ 2 + X i : Poly (Vars n)).totalDegree + (H i).totalDegree) :=
      totalDegree_mul _ _
    _ ≤ 2 + Finset.univ.sup (fun j : Vars n => (H j).totalDegree) :=
      Nat.add_le_add (by
        calc
          (X i ^ 2 + X i : Poly (Vars n)).totalDegree ≤
              max (X i ^ 2 : Poly (Vars n)).totalDegree (X i).totalDegree :=
            totalDegree_add _ _
          _ = 2 := by simp)
        (Finset.le_sup (f := fun j : Vars n => (H j).totalDegree)
          (Finset.mem_univ i))

theorem slotLinear_coefficient_degree_sup_lower
    (hn : 1 ≤ n) (H : Vars n → Poly (Vars n))
    (hH : IsSlotLinearRepair H) :
    2 * n - 2 ≤ Finset.univ.sup (fun i : Vars n => (H i).totalDegree) := by
  have hdegree := slotLinear_eval_degree_le H
  have hEval : MvPolynomial.aeval booleanMap (slotLinearSource H) = target n := hH.2
  rw [hEval, target_totalDegree hn] at hdegree
  omega

private theorem slotLinear_source_degree_lower_bound
    (hn : 1 ≤ n) (H : Vars n → Poly (Vars n))
    (hH : IsSlotLinearRepair H) :
    2 * n - 1 ≤ (slotLinearSource H).totalDegree := by
  have hsupLower := slotLinear_coefficient_degree_sup_lower hn H hH
  have hEval : MvPolynomial.aeval booleanMap (slotLinearSource H) = target n := hH.2
  have htargetNonzero : target n ≠ 0 := by
    intro hz
    have hdeg := target_totalDegree hn
    rw [hz, totalDegree_zero] at hdeg
    omega
  have hnotall : ¬ ∀ i : Vars n, H i = 0 := by
    intro hall
    have hevalzero : MvPolynomial.aeval booleanMap (slotLinearSource H) = 0 := by
      rw [slotLinear_boolean_eval]
      simp [hall]
    rw [hevalzero] at hEval
    exact htargetNonzero hEval.symm
  have hex : ∃ i : Vars n, H i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hnotall h
  letI : Nonempty (Vars n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨iMax, -, hMax⟩ :=
    (Finset.univ : Finset (Vars n)).exists_mem_eq_sup Finset.univ_nonempty
      (fun i => (H i).totalDegree)
  by_cases hD : Finset.univ.sup (fun i : Vars n => (H i).totalDegree) = 0
  · obtain ⟨i, hHi⟩ := hex
    have hle := Finset.le_sup (f := fun j : Vars n => (H j).totalDegree)
      (Finset.mem_univ i)
    have hzero : (H i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle)
    have hbound : 2 * n - 2 ≤ 0 := by rw [hD] at hsupLower; exact hsupLower
    have hsource := slotLinear_coefficient_degree_lower H i hHi
    omega
  · have hMaxNonzero : H iMax ≠ 0 := by
      intro hz
      have : (H iMax).totalDegree = 0 := by simp [hz]
      rw [this] at hMax
      exact hD hMax
    have hsource := slotLinear_coefficient_degree_lower H iMax hMaxNonzero
    rw [← hMax] at hsource
    rw [hMax] at hsupLower
    omega

theorem unrestricted_certificate :
    IsCertificate (target n) (unrestrictedSource n) := by
  constructor
  · simpa [zeroMap] using unrestricted_zero (n := n)
  · simpa [booleanMap] using unrestricted_boolean (n := n)

theorem unrestricted_degree_le :
    (unrestrictedSource n).totalDegree ≤ n := by
  unfold unrestrictedSource
  apply (totalDegree_add _ _).trans
  apply max_le
  · calc
      (∏ i : Vars n, (X (Sum.inl i : SourceVars n) +
          X (Sum.inr i : SourceVars n))).totalDegree ≤
        ∑ i : Vars n, ((X (Sum.inl i : SourceVars n) +
          X (Sum.inr i : SourceVars n) : Poly (SourceVars n)).totalDegree) :=
        totalDegree_finsetProd Finset.univ _
      _ ≤ ∑ i : Vars n, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using (totalDegree_add
          (X (Sum.inl i : SourceVars n) : Poly (SourceVars n))
          (X (Sum.inr i : SourceVars n) : Poly (SourceVars n)))
      _ = n := by simp
  · calc
      (∏ i : Vars n, (X (Sum.inl i : SourceVars n) :
          Poly (SourceVars n))).totalDegree ≤
        ∑ i : Vars n, (X (Sum.inl i : SourceVars n) :
          Poly (SourceVars n)).totalDegree :=
        totalDegree_finsetProd Finset.univ _
      _ = n := by simp

end
theorem unrestricted_degree_eq (hn : 1 ≤ n) :
    (unrestrictedSource n).totalDegree = n := by
  apply le_antisymm unrestricted_degree_le
  exact any_repair_source_degree_lower hn (unrestrictedSource n)
    unrestricted_certificate

private theorem unrestricted_minimum (hn : 1 ≤ n) :
    (unrestrictedSource n).totalDegree = n ∧
      ∀ S : Poly (SourceVars n), IsCertificate (target n) S →
        n ≤ S.totalDegree :=
  ⟨unrestricted_degree_eq hn, any_repair_source_degree_lower hn⟩
private theorem slotLinear_degree_eq {n : ℕ} (hn : 1 ≤ n) :
    (slotLinearSource (n := n) (telescopingCoefficient (n := n))).totalDegree =
      2 * n - 1 := by
  apply le_antisymm
  · simpa [telescopingRepairSource] using telescopingRepair_source_degree_le hn
  · exact slotLinear_source_degree_lower_bound (n := n) hn
      (telescopingCoefficient (n := n)) (telescopingRepair_certificate (n := n))

private theorem slotLinear_minimum {n : ℕ} (hn : 1 ≤ n) :
    (slotLinearSource (n := n) (telescopingCoefficient (n := n))).totalDegree =
        2 * n - 1 ∧
      ∀ H : Vars n → Poly (Vars n), IsSlotLinearRepair H →
        2 * n - 1 ≤ (slotLinearSource H).totalDegree :=
  ⟨slotLinear_degree_eq hn, slotLinear_source_degree_lower_bound (n := n) hn⟩

private theorem P0612 {n : ℕ} (hn : 1 ≤ n) :
    IsCertificate (target n) (unrestrictedSource n) ∧
    IsSlotLinearRepair (n := n) (telescopingCoefficient (n := n)) ∧
    (((unrestrictedSource n).totalDegree = n) ∧
      (∀ S : Poly (SourceVars n), IsCertificate (target n) S →
        n ≤ S.totalDegree)) ∧
    (((slotLinearSource (n := n) (telescopingCoefficient (n := n))).totalDegree =
        2 * n - 1) ∧
      (∀ H : Vars n → Poly (Vars n), IsSlotLinearRepair H →
        2 * n - 1 ≤ (slotLinearSource H).totalDegree)) :=
  ⟨unrestricted_certificate (n := n), telescopingRepair_certificate (n := n),
    unrestricted_minimum (n := n) hn, slotLinear_minimum hn⟩


theorem ArithmeticCircuit.evalWire_input
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m) (x : α) :
    c.evalWire (.input x) = X x := by
  cases c <;> rfl


theorem ArithmeticCircuit.evalWire_last_add
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m)
    (a b : CircuitWire α m) :
    (ArithmeticCircuit.add c a b).evalWire (.gate (Fin.last m)) =
      c.evalWire a + c.evalWire b := by
  simp [ArithmeticCircuit.evalWire]

theorem ArithmeticCircuit.evalWire_last_mul
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m)
    (a b : CircuitWire α m) :
    (ArithmeticCircuit.mul c a b).evalWire (.gate (Fin.last m)) =
      c.evalWire a * c.evalWire b := by
  simp [ArithmeticCircuit.evalWire]
theorem ArithmeticCircuit.evalWire_last_constant
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m) (k : K) :
    (ArithmeticCircuit.constant c k).evalWire (.gate (Fin.last m)) = C k := by
  simp [ArithmeticCircuit.evalWire]

theorem ArithmeticCircuit.evalWire_weaken_constant
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m) (k : K)
    (w : CircuitWire α m) :
    (ArithmeticCircuit.constant c k).evalWire
      (CircuitWire.weakenSucc w) = c.evalWire w := by
  cases w with
  | input x => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire_input]
  | gate i => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire,
      Fin.lastCases_castSucc]


theorem ArithmeticCircuit.evalWire_weaken_add
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m)
    (a b w : CircuitWire α m) :
    (ArithmeticCircuit.add c a b).evalWire
      (CircuitWire.weakenSucc w) = c.evalWire w := by
  cases w with
  | input x => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire_input]
  | gate i => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire,
      Fin.lastCases_castSucc]

theorem ArithmeticCircuit.evalWire_weaken_mul
    {α : Type u} {m : ℕ} (c : ArithmeticCircuit α m)
    (a b w : CircuitWire α m) :
    (ArithmeticCircuit.mul c a b).evalWire
      (CircuitWire.weakenSucc w) = c.evalWire w := by
  cases w with
  | input x => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire_input]
  | gate i => simp [CircuitWire.weakenSucc, ArithmeticCircuit.evalWire,
      Fin.lastCases_castSucc]

theorem repairCircuitStep_partial_eval {n : ℕ} (s : RepairCircuitState n)
    (i : Vars n) :
    (repairCircuitStep s i).circuit.evalWire
        (repairCircuitStep s i).partialValue =
      (X (Sum.inl i) : Poly (SourceVars n)) ^ 2 *
          s.circuit.evalWire s.partialValue +
        X (Sum.inr i) * s.circuit.evalWire s.suffix := by
  simp [repairCircuitStep, ArithmeticCircuit.evalWire_input,
    ArithmeticCircuit.evalWire_weaken_add, ArithmeticCircuit.evalWire_weaken_mul,
    ArithmeticCircuit.evalWire_last_add, ArithmeticCircuit.evalWire_last_mul]
  ring

theorem repairCircuitStep_suffix_eval {n : ℕ} (s : RepairCircuitState n)
    (i : Vars n) :
    (repairCircuitStep s i).circuit.evalWire
        (repairCircuitStep s i).suffix =
      (X (Sum.inl i) : Poly (SourceVars n)) *
        s.circuit.evalWire s.suffix := by
  simp [repairCircuitStep, ArithmeticCircuit.evalWire_input,
    ArithmeticCircuit.evalWire_weaken_add, ArithmeticCircuit.evalWire_weaken_mul,
    ArithmeticCircuit.evalWire_last_add, ArithmeticCircuit.evalWire_last_mul]
theorem listProductSource_rename {n : ℕ} (xs : List (Vars n)) :
    listProductSource xs =
      MvPolynomial.rename Sum.inl (listProductX xs) := by
  induction xs with
  | nil => simp [listProductSource, listProductX]
  | cons i is ih =>
      change (X (Sum.inl i) : Poly (SourceVars n)) * listProductSource is =
        MvPolynomial.rename Sum.inl
          ((X i : Poly (Vars n)) * listProductX is)
      rw [map_mul, MvPolynomial.rename_X, ih]

theorem slotLinearSource_add {n : ℕ} (H G : Vars n → Poly (Vars n)) :
    slotLinearSource (fun i => H i + G i) =
      slotLinearSource H + slotLinearSource G := by
  classical
  unfold slotLinearSource
  simp only [map_add, mul_add]
  rw [Finset.sum_add_distrib]

theorem slotLinearSource_scale {n : ℕ} (c : Poly (Vars n))
    (H : Vars n → Poly (Vars n)) :
    slotLinearSource (fun i => c * H i) =
      MvPolynomial.rename Sum.inl c * slotLinearSource H := by
  classical
  unfold slotLinearSource
  simp only [map_mul]
  calc
    (∑ i : Vars n, X (Sum.inr i) * (MvPolynomial.rename Sum.inl c *
        MvPolynomial.rename Sum.inl (H i))) =
      ∑ i : Vars n, MvPolynomial.rename Sum.inl c *
        (X (Sum.inr i) * MvPolynomial.rename Sum.inl (H i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = MvPolynomial.rename Sum.inl c *
        ∑ i : Vars n, X (Sum.inr i) * MvPolynomial.rename Sum.inl (H i) := by
          rw [Finset.mul_sum]

theorem slotLinearSource_single {n : ℕ} (i : Vars n) (p : Poly (Vars n)) :
    slotLinearSource (fun j => if j = i then p else 0) =
      X (Sum.inr i) * MvPolynomial.rename Sum.inl p := by
  classical
  unfold slotLinearSource
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim


theorem repairCircuitBuild_correct {n : ℕ} (xs : List (Vars n)) :
    (repairCircuitBuild xs).circuit.evalWire
        (repairCircuitBuild xs).partialValue = repairList xs ∧
      (repairCircuitBuild xs).circuit.evalWire
        (repairCircuitBuild xs).suffix = listProductSource xs := by
  induction xs with
  | nil =>
      constructor
      · change (ArithmeticCircuit.constant
          (ArithmeticCircuit.constant ArithmeticCircuit.nil 0) 1).evalWire
            (CircuitWire.weakenSucc (.gate (Fin.last 0))) = 0
        rw [ArithmeticCircuit.evalWire_weaken_constant,
          ArithmeticCircuit.evalWire_last_constant]
        simp
      · change (ArithmeticCircuit.constant
          (ArithmeticCircuit.constant ArithmeticCircuit.nil 0) 1).evalWire
            (.gate (Fin.last 1)) = 1
        rw [ArithmeticCircuit.evalWire_last_constant]
        simp
  | cons i is ih =>
      rw [repairCircuitBuild]
      rw [repairCircuitStep_partial_eval, repairCircuitStep_suffix_eval,
        ih.1, ih.2]
      constructor <;> simp [repairList, listProductSource, add_comm, mul_comm,
        mul_left_comm, mul_assoc]

theorem repairCircuitBuild_gate_count {n : ℕ} (xs : List (Vars n)) :
    (repairCircuitBuild xs).gates = 5 * xs.length + 2 := by
  induction xs with
  | nil => simp [repairCircuitBuild, repairCircuitBase]
  | cons i is ih =>
      simp [repairCircuitBuild, repairCircuitStep, ih]
      omega

theorem repairList_zero {n : ℕ} (xs : List (Vars n)) :
    MvPolynomial.aeval (zeroMap (n := n)) (repairList xs) = 0 := by
  induction xs with
  | nil => simp [repairList]
  | cons i is ih =>
      have ih' : MvPolynomial.aeval (Sum.elim
          (fun i : Vars n => (X i : Poly (Vars n))) (fun _ => 0))
          (repairList is) = 0 := by
        simpa [zeroMap] using ih
      simp [repairList, zeroMap, ih', MvPolynomial.aeval_X]

theorem listProductSource_boolean {n : ℕ} (xs : List (Vars n)) :
    MvPolynomial.aeval (booleanMap (n := n)) (listProductSource xs) =
      listProductX xs := by
  induction xs with
  | nil => simp [listProductSource, listProductX]
  | cons i is ih =>
      change MvPolynomial.aeval (booleanMap (n := n))
          ((X (Sum.inl i) : Poly (SourceVars n)) * listProductSource is) =
        (X i : Poly (Vars n)) * listProductX is
      rw [map_mul, ih]
      simp [booleanMap, MvPolynomial.aeval_X]

theorem repairList_boolean {n : ℕ} (xs : List (Vars n)) :
    MvPolynomial.aeval (booleanMap (n := n)) (repairList xs) =
      listProductSquare xs + listProductX xs := by
  induction xs with
  | nil =>
      simp [repairList, listProductSquare, listProductX, add_self_poly]
  | cons i is ih =>
      rw [repairList, map_add, map_mul, map_mul, listProductSource_boolean, ih]
      have hW : MvPolynomial.aeval (booleanMap (n := n))
          (X (Sum.inr i) : Poly (SourceVars n)) =
            (X i : Poly (Vars n)) ^ 2 + X i := by
        simp [booleanMap]
      have hBase : MvPolynomial.aeval (booleanMap (n := n))
          (X (Sum.inl i) : Poly (SourceVars n)) = (X i : Poly (Vars n)) := by
        simp [booleanMap, MvPolynomial.aeval_X_left_apply]
      have hX : MvPolynomial.aeval (booleanMap (n := n))
          ((X (Sum.inl i) : Poly (SourceVars n)) ^ 2) =
            (X i : Poly (Vars n)) ^ 2 := by
        calc
          _ = (MvPolynomial.aeval (booleanMap (n := n))
              (X (Sum.inl i) : Poly (SourceVars n))) ^ 2 := map_pow _ _ _
          _ = (X i : Poly (Vars n)) ^ 2 := congrArg (fun p => p ^ 2) hBase
      rw [hW, hX]
      let P := listProductX is
      let Q := listProductSquare is
      have hP : listProductX (i :: is) = X i * P := rfl
      have hQ : listProductSquare (i :: is) = (X i : Poly (Vars n)) ^ 2 * Q := rfl
      rw [hP, hQ]
      change ((X i : Poly (Vars n)) ^ 2 + X i) * P +
          (X i : Poly (Vars n)) ^ 2 * (Q + P) =
        (X i : Poly (Vars n)) ^ 2 * Q + X i * P
      calc
        ((X i : Poly (Vars n)) ^ 2 + X i) * P +
            (X i : Poly (Vars n)) ^ 2 * (Q + P) =
          X i * P + ((X i : Poly (Vars n)) ^ 2 * P +
            (X i : Poly (Vars n)) ^ 2 * P) +
              (X i : Poly (Vars n)) ^ 2 * Q := by ring
        _ = X i * P + 0 + (X i : Poly (Vars n)) ^ 2 * Q := by
          rw [add_self_poly]
        _ = (X i : Poly (Vars n)) ^ 2 * Q + X i * P := by ring

theorem repairList_slotLinear {n : ℕ} (xs : List (Vars n)) :
    ∃ H : Vars n → Poly (Vars n), repairList xs = slotLinearSource H := by
  induction xs with
  | nil =>
      refine ⟨fun _ => 0, ?_⟩
      simp [repairList, slotLinearSource]
  | cons i is ih =>
      obtain ⟨H, hH⟩ := ih
      refine ⟨fun j => (if j = i then listProductX is else 0) +
        (X i : Poly (Vars n)) ^ 2 * H j, ?_⟩
      rw [repairList, slotLinearSource_add, slotLinearSource_single,
        slotLinearSource_scale, hH, ← listProductSource_rename]
      simp [MvPolynomial.rename_X]


theorem unrestrictedCircuitStep_shifted_eval {n : ℕ}
    (s : UnrestrictedCircuitState n) (i : Vars n) :
    (unrestrictedCircuitStep s i).circuit.evalWire
        (unrestrictedCircuitStep s i).shiftedProduct =
      ((X (Sum.inl i) : Poly (SourceVars n)) +
        X (Sum.inr i)) * s.circuit.evalWire s.shiftedProduct := by
  simp [unrestrictedCircuitStep, ArithmeticCircuit.evalWire_input,
    ArithmeticCircuit.evalWire_weaken_add, ArithmeticCircuit.evalWire_weaken_mul,
    ArithmeticCircuit.evalWire_last_add, ArithmeticCircuit.evalWire_last_mul]

theorem unrestrictedCircuitStep_x_eval {n : ℕ}
    (s : UnrestrictedCircuitState n) (i : Vars n) :
    (unrestrictedCircuitStep s i).circuit.evalWire
        (unrestrictedCircuitStep s i).xProduct =
      (X (Sum.inl i) : Poly (SourceVars n)) *
        s.circuit.evalWire s.xProduct := by
  simp [unrestrictedCircuitStep, ArithmeticCircuit.evalWire_input,
    ArithmeticCircuit.evalWire_weaken_add, ArithmeticCircuit.evalWire_weaken_mul,
    ArithmeticCircuit.evalWire_last_add, ArithmeticCircuit.evalWire_last_mul]

theorem unrestrictedCircuitBuild_correct {n : ℕ} (xs : List (Vars n)) :
    (unrestrictedCircuitBuild xs).circuit.evalWire
        (unrestrictedCircuitBuild xs).shiftedProduct = listProductShiftSource xs ∧
      (unrestrictedCircuitBuild xs).circuit.evalWire
        (unrestrictedCircuitBuild xs).xProduct = listProductSource xs := by
  induction xs with
  | nil =>
      constructor
      · change (ArithmeticCircuit.constant ArithmeticCircuit.nil 1).evalWire
          (.gate (Fin.last 0)) = 1
        rw [ArithmeticCircuit.evalWire_last_constant]
        simp [listProductShiftSource]
      · change (ArithmeticCircuit.constant ArithmeticCircuit.nil 1).evalWire
          (.gate (Fin.last 0)) = 1
        rw [ArithmeticCircuit.evalWire_last_constant]
        simp [listProductSource]
  | cons i is ih =>
      rw [unrestrictedCircuitBuild, unrestrictedCircuitStep_shifted_eval,
        unrestrictedCircuitStep_x_eval, ih.1, ih.2]
      constructor <;> simp [listProductShiftSource, listProductSource, mul_add]

theorem unrestrictedCircuitBuild_gate_count {n : ℕ} (xs : List (Vars n)) :
    (unrestrictedCircuitBuild xs).gates = 3 * xs.length + 1 := by
  induction xs with
  | nil => simp [unrestrictedCircuitBuild, unrestrictedCircuitBase]
  | cons i is ih =>
      simp [unrestrictedCircuitBuild, unrestrictedCircuitStep, ih]
      omega

theorem unrestrictedCircuitOutput_eval {n : ℕ} (xs : List (Vars n)) :
    (unrestrictedCircuitOutput (unrestrictedCircuitBuild xs)).evalWire
      (.gate (Fin.last (unrestrictedCircuitBuild xs).gates)) =
        listProductShiftSource xs + listProductSource xs := by
  rw [unrestrictedCircuitOutput, ArithmeticCircuit.evalWire_last_add]
  exact congrArg₂ (· + ·)
    (unrestrictedCircuitBuild_correct xs).1
    (unrestrictedCircuitBuild_correct xs).2

theorem unrestrictedCircuitOutput_gate_count {n : ℕ} (xs : List (Vars n)) :
    (unrestrictedCircuitBuild xs).gates + 1 = 3 * xs.length + 2 := by
  rw [unrestrictedCircuitBuild_gate_count]

theorem allVariablesList_length (n : ℕ) : (allVariablesList n).length = n := by
  simp [allVariablesList]

theorem allVariablesList_nodup (n : ℕ) : (allVariablesList n).Nodup := by
  exact List.nodup_finRange n

theorem listProductX_all (n : ℕ) :
    listProductX (allVariablesList n) =
      ∏ i : Vars n, (X i : Poly (Vars n)) := by
  simp [listProductX, allVariablesList, Fin.prod_univ_def]

theorem listProductSquare_all (n : ℕ) :
    listProductSquare (allVariablesList n) =
      ∏ i : Vars n, (X i : Poly (Vars n)) ^ 2 := by
  simp [listProductSquare, allVariablesList, Fin.prod_univ_def]

theorem listProductSource_all (n : ℕ) :
    listProductSource (allVariablesList n) =
      ∏ i : Vars n, (X (Sum.inl i) : Poly (SourceVars n)) := by
  simp [listProductSource, allVariablesList, Fin.prod_univ_def]

theorem listProductShiftSource_all (n : ℕ) :
    listProductShiftSource (allVariablesList n) =
      ∏ i : Vars n,
        ((X (Sum.inl i) : Poly (SourceVars n)) + X (Sum.inr i)) := by
  simp [listProductShiftSource, allVariablesList, Fin.prod_univ_def]

theorem repairList_all_certificate (n : ℕ) :
    IsCertificate (target n) (repairList (allVariablesList n)) := by
  change MvPolynomial.aeval zeroMap (repairList (allVariablesList n)) = 0 ∧
    MvPolynomial.aeval booleanMap (repairList (allVariablesList n)) = target n
  constructor
  · exact repairList_zero (allVariablesList n)
  · rw [repairList_boolean, listProductSquare_all, listProductX_all, target]

theorem unrestrictedCircuit_all_evaluates (n : ℕ) :
    (unrestrictedCircuitOutput (unrestrictedCircuitBuild (allVariablesList n))).evalWire
      (.gate (Fin.last (unrestrictedCircuitBuild (allVariablesList n)).gates)) =
        unrestrictedSource n := by
  rw [unrestrictedCircuitOutput_eval, listProductShiftSource_all,
    listProductSource_all, unrestrictedSource]

theorem slotLinearCircuit_all_certificate (n : ℕ) :
    ∃ H : Vars n → Poly (Vars n),
      IsSlotLinearRepair H ∧
        IsCertificate (target n) (slotLinearSource H) ∧
        repairList (allVariablesList n) = slotLinearSource H := by
  obtain ⟨H, hH⟩ := repairList_slotLinear (allVariablesList n)
  have hcert : IsCertificate (target n) (slotLinearSource H) := by
    rw [← hH]
    exact repairList_all_certificate n
  have hrepair : IsSlotLinearRepair H := by
    constructor
    · rw [← hH]
      exact (repairList_all_certificate n).1
    · rw [← hH]
      exact (repairList_all_certificate n).2
  exact ⟨H, hrepair, hcert, hH⟩

theorem slotLinearCircuit_all_optimal_lower (hn : 1 ≤ n) :
    2 * n - 1 ≤
      (repairList (allVariablesList n)).totalDegree := by
  obtain ⟨H, hrepair, hcert, hEq⟩ := slotLinearCircuit_all_certificate n
  rw [hEq]
  exact slotLinear_source_degree_lower_bound (n := n) hn H hrepair
theorem listProductSource_degree_le {n : ℕ} (xs : List (Vars n)) :
    (listProductSource xs).totalDegree ≤ xs.length := by
  induction xs with
  | nil => simp [listProductSource]
  | cons i is ih =>
      change ((X (Sum.inl i) : Poly (SourceVars n)) *
        listProductSource is).totalDegree ≤ is.length + 1
      calc
        ((X (Sum.inl i) : Poly (SourceVars n)) *
            listProductSource is).totalDegree ≤
          (X (Sum.inl i) : Poly (SourceVars n)).totalDegree +
            (listProductSource is).totalDegree := totalDegree_mul _ _
        _ ≤ 1 + is.length := Nat.add_le_add (by simp) ih
        _ = is.length + 1 := by omega

theorem repairList_degree_le_nonempty {n : ℕ} :
    ∀ (xs : List (Vars n)), xs ≠ [] →
      (repairList xs).totalDegree ≤ 2 * xs.length - 1 := by
  intro xs
  induction xs with
  | nil =>
      intro h
      exact (h rfl).elim
  | cons i is ih =>
      intro _
      by_cases hnil : is = []
      · subst is
        simpa [repairList, listProductSource] using
          (show (X (Sum.inr i) : Poly (SourceVars n)).totalDegree ≤ 1 by simp)
      · have hrest := ih hnil
        have hlen : 1 ≤ is.length := by
          cases is with
          | nil => contradiction
          | cons j js => simp
        have hfirst :
            (X (Sum.inr i) * listProductSource is : Poly (SourceVars n)).totalDegree
              ≤ is.length + 1 := by
          calc
            _ ≤ (X (Sum.inr i) : Poly (SourceVars n)).totalDegree +
                (listProductSource is).totalDegree := totalDegree_mul _ _
            _ ≤ 1 + is.length := Nat.add_le_add (by simp)
                (listProductSource_degree_le is)
            _ = is.length + 1 := by omega
        have hsecond :
            ((X (Sum.inl i) : Poly (SourceVars n)) ^ 2 *
                repairList is).totalDegree ≤
              2 + (2 * is.length - 1) := by
          calc
            _ ≤ ((X (Sum.inl i) : Poly (SourceVars n)) ^ 2).totalDegree +
                (repairList is).totalDegree := totalDegree_mul _ _
            _ ≤ 2 + (2 * is.length - 1) := Nat.add_le_add (by simp) hrest
        calc
          (repairList (i :: is)).totalDegree ≤
              max (X (Sum.inr i) * listProductSource is).totalDegree
                ((X (Sum.inl i) ^ 2 * repairList is).totalDegree) := by
            simp only [repairList]
            exact totalDegree_add _ _
          _ ≤ 2 * (i :: is).length - 1 := by
            apply Nat.max_le.mpr
            constructor
            · simp only [List.length_cons]
              omega
            · simp only [List.length_cons]
              omega

theorem slotLinearCircuit_all_degree (hn : 1 ≤ n) :
    (repairList (allVariablesList n)).totalDegree = 2 * n - 1 := by
  apply le_antisymm
  · have hne : allVariablesList n ≠ [] := by
      intro h
      have hlen := allVariablesList_length n
      simp [h] at hlen
      omega
    have hupper := repairList_degree_le_nonempty
      (allVariablesList n) hne
    rw [allVariablesList_length] at hupper
    exact hupper
  · exact slotLinearCircuit_all_optimal_lower hn
theorem sourceInputCount (n : ℕ) :
    Fintype.card (SourceVars n) = 2 * n := by
  simp [SourceVars, Vars]
  omega

theorem slotLinearCircuit_all_gate_count (n : ℕ) :
    (repairCircuitBuild (allVariablesList n)).gates = 5 * n + 2 := by
  rw [repairCircuitBuild_gate_count, allVariablesList_length]

theorem slotLinearCircuit_all_size (n : ℕ) :
    (repairCircuitBuild (allVariablesList n)).circuit.size = 7 * n + 2 := by
  rw [ArithmeticCircuit.size, slotLinearCircuit_all_gate_count, sourceInputCount]
  omega

theorem unrestrictedCircuit_all_gate_count (n : ℕ) :
    (unrestrictedCircuitBuild (allVariablesList n)).gates + 1 = 3 * n + 2 := by
  rw [unrestrictedCircuitOutput_gate_count, allVariablesList_length]

theorem unrestrictedCircuit_all_size (n : ℕ) :
    (unrestrictedCircuitOutput (unrestrictedCircuitBuild (allVariablesList n))).size =
      5 * n + 2 := by
  rw [ArithmeticCircuit.size, unrestrictedCircuit_all_gate_count, sourceInputCount]
  omega

end P06RepairSeparation

open P06RepairSeparation

/-- Both explicit DAGs compute certificates meeting the two exact degree minima.
Inputs and every arithmetic/constant gate are counted in `size`. -/
theorem solution {n : ℕ} (hn : 1 ≤ n) :
    P06_12_CircuitStatement n hn := by
  refine ⟨allVariablesList_nodup n, repairList_all_certificate n,
    slotLinearCircuit_all_certificate n, slotLinearCircuit_all_degree hn,
    slotLinear_source_degree_lower_bound (n := n) hn,
    (repairCircuitBuild_correct (allVariablesList n)).1,
    slotLinearCircuit_all_gate_count n, rfl, slotLinearCircuit_all_size n,
    unrestrictedCircuit_all_evaluates n, unrestricted_certificate (n := n),
    unrestricted_degree_eq hn, any_repair_source_degree_lower (n := n) hn,
    unrestrictedCircuit_all_gate_count n, rfl, unrestrictedCircuit_all_size n⟩

#print axioms solution
