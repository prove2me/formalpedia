-- Prove2me | solution 1 for NullConeRadiative.bosonic_entropy_chernoff_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:12:41.18293+00:00
-- url     : https://prove2.me/submissions/ff2882e7-211b-45f4-9f42-71b0b3aef630

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Finset

-- BEGIN SOLUTION HELPERS
private theorem bose_box {I : Type*} [Fintype I] (S : Finset (I → ℕ)) (hn : S.Nonempty)
    (ω : I → ℝ) (hw : ∀ i, 0 < ω i) (β E : ℝ) (hb : 0 < β)
    (budget : ∀ n ∈ S, (∑ i, (n i : ℝ)*ω i) ≤ E) :
    Real.log (S.card : ℝ) ≤ β*E - ∑ i, Real.log (1-Real.exp (-β*ω i)) := by
  classical
  let r (i : I) := Real.exp (-β*ω i)
  have hr (i : I) : 0 < r i := Real.exp_pos _
  have hr1 (i : I) : r i < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (hw i))
  let box (i : I) := range (S.sup (fun n => n i) + 1)
  have inside : S ⊆ Fintype.piFinset box := by
    intro n hn
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun m : I → ℕ => m i) hn))
  have term (n : I → ℕ) (hn : n ∈ S) :
      Real.exp (-β*E) ≤ ∏ i, r i ^ n i := by
    calc
      _ ≤ Real.exp (-β * ∑ i, (n i : ℝ)*ω i) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (budget n hn) (neg_nonpos.mpr hb.le))
      _ = _ := by
        rw [Finset.mul_sum,Real.exp_sum]
        apply prod_congr rfl
        intro i _
        rw [show r i ^ n i = Real.exp ((n i : ℝ)*(-β*ω i)) from (Real.exp_nat_mul _ _).symm]
        congr 1
        ring
  have geometric (i : I) : (∑ n ∈ box i, r i ^ n) ≤ (1-r i)⁻¹ := by
    have h := hasSum_geometric_of_lt_one (hr i).le (hr1 i)
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum _ fun _ _ => pow_nonneg (hr i).le _
  have bound : (S.card : ℝ)*Real.exp (-β*E) ≤ ∏ i, (1-r i)⁻¹ := by
    calc
      _ = ∑ _n ∈ S, Real.exp (-β*E) := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ∏ i, r i ^ n i := sum_le_sum term
      _ ≤ ∑ n ∈ Fintype.piFinset box, ∏ i, r i ^ n i :=
        sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => prod_nonneg (fun i _ => pow_nonneg (hr i).le _))
      _ = ∏ i, ∑ n ∈ box i, r i ^ n := (prod_univ_sum box (fun i n => r i ^ n)).symm
      _ ≤ _ := prod_le_prod (fun i _ => sum_nonneg fun _ _ => pow_nonneg (hr i).le _) (fun i _ => geometric i)
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have logs := Real.log_le_log (mul_pos hp (Real.exp_pos _)) bound
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_prod (fun i _ => inv_ne_zero (sub_pos.mpr (hr1 i)).ne')] at logs
  simp only [Real.log_inv,Finset.sum_neg_distrib] at logs
  change Real.log (S.card : ℝ) ≤ β*E - ∑ i, Real.log (1-r i)
  linarith

theorem solution {ι : Type*} [DecidableEq ι] (S : Finset (ι →₀ ℕ)) (hS : S.Nonempty)
    (ω : ι → ℝ) (hw : ∀ i, 0 < ω i) (β E : ℝ) (hβ : 0 < β)
    (budget : ∀ n ∈ S, n.sum (fun i k => (k : ℝ)*ω i) ≤ E) :
    let M := S.biUnion (fun n => n.support)
    Real.log (S.card : ℝ) ≤ β*E - ∑ i ∈ M, Real.log (1-Real.exp (-β*ω i)) ∧
    (Summable (fun i => -Real.log (1-Real.exp (-β*ω i))) →
      Real.log (S.card : ℝ) ≤ β*E + ∑' i, -Real.log (1-Real.exp (-β*ω i))) := by
  classical
  intro M
  let restrict (n : ι →₀ ℕ) (i : M) := n i
  have supported (n : ι →₀ ℕ) (hn : n ∈ S) : n.support ⊆ M :=
    fun _ hi => mem_biUnion.mpr ⟨n,hn,hi⟩
  have inj : Set.InjOn restrict (↑S) := by
    intro x hx y hy he
    ext i
    by_cases hi : i ∈ M
    · exact congrFun he ⟨i,hi⟩
    · have hx0 : x i = 0 := by
        by_contra h
        exact hi (supported _ hx (Finsupp.mem_support_iff.mpr h))
      have hy0 : y i = 0 := by
        by_contra h
        exact hi (supported _ hy (Finsupp.mem_support_iff.mpr h))
      rw [hx0,hy0]
  have cost (n : ι →₀ ℕ) (hn : n ∈ S) : (∑ i : M, ((restrict n i : ℕ):ℝ)*ω i) ≤ E := by
    change (∑ i : M, (n (i : ι) : ℝ)*ω i) ≤ E
    rw [Finset.sum_coe_sort M (fun i : ι => (n i : ℝ)*ω i)]
    rw [← n.sum_of_support_subset (supported _ hn) (fun i k => (k : ℝ)*ω i) (by simp)]
    exact budget n hn
  have finiteBound := bose_box (S.image restrict) (hS.image restrict) (fun i : M => ω i)
    (fun i => hw i) β E hβ (fun n hn => by obtain ⟨u,hu,rfl⟩ := mem_image.mp hn; exact cost u hu)
  rw [card_image_of_injOn inj,Finset.sum_coe_sort M (fun i : ι => Real.log (1-Real.exp (-β*ω i)))] at finiteBound
  refine ⟨finiteBound,?_⟩
  intro thermal
  have hc (i : ι) : 0 ≤ -Real.log (1-Real.exp (-β*ω i)) := by
    have hn : -β*ω i < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (hw i)
    exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr hn).le)
      (sub_le_self _ (Real.exp_pos _).le))
  have ht := thermal.sum_le_tsum M (fun i _ => hc i)
  rw [Finset.sum_neg_distrib] at ht
  linarith
