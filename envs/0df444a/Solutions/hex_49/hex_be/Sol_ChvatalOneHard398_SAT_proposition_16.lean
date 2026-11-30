-- Prove2me | solution 1 for ChvatalOneHard398.SAT.proposition_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:02:07.116801+00:00
-- url     : https://prove2.me/submissions/b364db9e-7a5f-41c0-b2b3-6a42dedc64c6

import Mathlib
import Theorems.hex_5d.hex_aa.Thm_ChvatalOneHard398_SAT_latticeFormula_polyTime
import Theorems.hex_4d.hex_5e.Thm_ChvatalOneHard398_SAT_lemma_18_core
import Theorems.hex_8b.hex_7a.Thm_ChvatalOneHard398_SAT_lemma_21_core
import Theorems.hex_f1.hex_b2.Thm_ChvatalOneHard398_SAT_residue_formula_count
import Theorems.hex_a8.hex_85.Thm_ChvatalOneHard398_SAT_proposition_24
namespace ChvatalOneHard398.SAT.P16Glue
open ChvatalOneHard398.SAT
def shift (a : Params) : Params := {a with t := fun i => a.t i + ((2 : ℤ)^(a.h-1)-1)}
theorem latticeFormula_eq (a : Params) :
    latticeFormula a = exactToSAT (functionalExact (residueSystem (shift a)).model) := rfl
theorem mem_kernel_iff {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (y : Fin m → ℤ) :
    y ∈ congruenceKernel D H ↔ ∀ i, (D : ℤ) ∣ ∑ j, H i j * y j := Iff.rfl
theorem kernel_sub_comm {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (u v : Fin m → ℤ) :
    (fun i => u i - v i) ∈ congruenceKernel D H ↔ (fun i => v i - u i) ∈ congruenceKernel D H := by
  have key : ∀ u v : Fin m → ℤ, (fun i => u i - v i) ∈ congruenceKernel D H →
      (fun i => v i - u i) ∈ congruenceKernel D H := by
    intro u v h
    have := (congruenceKernel D H).neg_mem h
    convert this using 1
    funext i; simp
  exact ⟨key u v, key v u⟩
theorem pow_split (h : ℕ) (hh : 1 ≤ h) : (2:ℤ)^h = 2 * 2^(h-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp [pow_succ]; ring
noncomputable def candEquiv (a : Params) (hh : 1 ≤ a.h) :
    residueCandidates (shift a) ≃ candidateVectors a where
  toFun c := ⟨fun i => a.t i + ((2 : ℤ)^(a.h-1)-1) - c.1 i, by
    obtain ⟨c, hk, hb⟩ := c
    have hp := pow_split a.h hh
    change (fun i => c i - (a.t i + ((2 : ℤ)^(a.h-1)-1))) ∈ congruenceKernel a.D a.H at hk
    change ∀ i : Fin a.m, 0 ≤ c i ∧ c i ≤ 2 ^ a.h - 1 at hb
    refine ⟨?_, fun i => ?_⟩
    · have h2 := (congruenceKernel a.D a.H).neg_mem hk
      convert h2 using 1
      funext i; show _ = -(c i - (a.t i + ((2:ℤ)^(a.h-1)-1))); ring
    · have hc := hb i
      constructor <;> linarith [hc.1, hc.2]⟩
  invFun y := ⟨fun i => a.t i + ((2 : ℤ)^(a.h-1)-1) - y.1 i, by
    obtain ⟨y, hk, hb⟩ := y
    have hp := pow_split a.h hh
    change (fun i => (a.t i + ((2 : ℤ)^(a.h-1)-1) - y i) - (a.t i + ((2 : ℤ)^(a.h-1)-1)))
      ∈ congruenceKernel a.D a.H ∧ ∀ i : Fin a.m, 0 ≤ a.t i + ((2 : ℤ)^(a.h-1)-1) - y i ∧
        a.t i + ((2 : ℤ)^(a.h-1)-1) - y i ≤ 2 ^ a.h - 1
    refine ⟨?_, fun i => ?_⟩
    · have h2 := (congruenceKernel a.D a.H).neg_mem hk
      convert h2 using 1
      funext i; simp
    · have hc := hb i
      constructor <;> linarith [hc.1, hc.2]⟩
  left_inv c := by apply Subtype.ext; funext i; simp
  right_inv y := by apply Subtype.ext; funext i; simp
theorem le_foldl_max (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b ∧ ∀ q ∈ l, q ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max b x)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem pmax_ge_two (a : Params) (ha : a.Valid) : 2 ≤ a.pmax := by
  obtain ⟨_, _, hh, _, hp2, _, hprod, _⟩ := ha
  have hne : a.p ≠ [] := by
    intro h
    have h1 : a.prod = 1 := by simp [Params.prod, h]
    have : 2 ≤ 2 ^ a.h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) hh
    omega
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil a.p hne
  exact le_trans (hp2 q hq) ((le_foldl_max a.p 0).2 q hq)
theorem candidate_subsingleton (a : Params) (ha : a.Valid) (hthin : IsThin a) :
    Subsingleton (candidateVectors a) := by
  constructor
  rintro ⟨y, hy, hby⟩ ⟨y', hy', hby'⟩
  by_contra hne
  have hne' : y ≠ y' := fun h => hne (by subst h; rfl)
  set d : Fin a.m → ℤ := fun i => y i - y' i with hd
  have hdk : d ∈ congruenceKernel a.D a.H := by
    have := (congruenceKernel a.D a.H).sub_mem hy hy'
    convert this using 1
    funext i; rfl
  have hdne : d ≠ 0 := by
    intro h0; apply hne'; funext i; have := congrFun h0 i; simp [d] at this; linarith
  have hbound : ∀ i, |(d i : ℝ)| ≤ (2:ℝ)^a.h - 1 := by
    intro i
    obtain ⟨_, _, hh, _⟩ := ha
    have hp := pow_split a.h hh
    have h1 := hby i; have h2 := hby' i
    have : |d i| ≤ 2 ^ a.h - 1 := by
      rw [abs_le]; constructor <;> simp only [d] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hc : ((|d i| : ℤ) : ℝ) ≤ (((2:ℤ) ^ a.h - 1 : ℤ) : ℝ) := by exact_mod_cast this
    simpa using hc
  have hmem : zVec d ∈ congruenceLattice a.D a.H :=
    Submodule.subset_span ⟨d, hdk, rfl⟩
  have hzne : zVec d ≠ 0 := by
    intro h0; apply hdne; funext i
    have := congrArg (fun v : E a.m => v i) h0
    simpa [zVec] using this
  have hlam : RegevLWE.SmoothingLB.lambda1 (congruenceLattice a.D a.H) ≤ ‖zVec d‖ := by
    apply csInf_le
    · exact ⟨0, by rintro r ⟨v, _, _, rfl⟩; exact norm_nonneg _⟩
    · exact ⟨zVec d, hmem, hzne, rfl⟩
  have hm : 1 ≤ a.m := ha.1
  have hpm := pmax_ge_two a ha
  have hnorm : ‖zVec d‖ ≤ Real.sqrt a.m * ((2:ℝ)^a.h - 1) := by
    rw [EuclideanSpace.norm_eq]
    have hH : 0 ≤ (2:ℝ)^a.h - 1 := by
      have : (1:ℝ) ≤ 2^a.h := one_le_pow₀ (by norm_num)
      linarith
    rw [show Real.sqrt a.m * ((2:ℝ)^a.h - 1) = Real.sqrt (a.m * ((2:ℝ)^a.h - 1)^2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH]]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖(zVec d) i‖ ^ 2 ≤ ∑ _i : Fin a.m, ((2:ℝ)^a.h - 1)^2 := by
          apply Finset.sum_le_sum; intro i _
          have := hbound i
          simp only [zVec, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = a.m * ((2:ℝ)^a.h - 1)^2 := by simp
  have hthin' := hthin
  unfold IsThin at hthin'
  have hH1 : 1 ≤ (2:ℝ)^a.h - 1 := by
    have : (2:ℝ) ≤ 2^a.h := by
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^a.h := pow_le_pow_right₀ (by norm_num) ha.2.2.1
    linarith
  have hmR : (1:ℝ) ≤ a.m := by exact_mod_cast hm
  have hsq : Real.sqrt a.m ≤ (a.m : ℝ) ^ (3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
  have hpmR : (2:ℝ) ≤ a.pmax := by exact_mod_cast hpm
  have : Real.sqrt a.m * ((2:ℝ)^a.h - 1) ≤ (a.m:ℝ) ^ (3/2 : ℝ) * a.pmax * ((2:ℝ)^a.h-1) / 2 := by
    have h0 : 0 ≤ Real.sqrt a.m := Real.sqrt_nonneg _
    have h3 : 0 ≤ (a.m:ℝ) ^ (3/2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (2:ℝ)^a.h - 1 by linarith),
      mul_le_mul_of_nonneg_left hpmR (mul_nonneg h3 (show 0 ≤ (2:ℝ)^a.h - 1 by linarith))]
  linarith
theorem proposition_16_glue :
    PolyTime encParams encFormula latticeFormula ∧
    ∀ a : Params, a.Valid →
      (latticeFormula a).WellFormed ∧
      (∀ T ∈ (latticeFormula a).clauses, T.card ≤ 3) ∧
      Nonempty (assignments (latticeFormula a) ≃ candidateVectors a) ∧
      (IsThin a → hereditaryRankOne (satPolytope (latticeFormula a)) ∧
        Subsingleton (assignments (latticeFormula a))) ∧
      (latticeFormula a).N ≤ formulaBound a := by
  refine ⟨latticeFormula_polyTime, fun a ha => ?_⟩
  have ha' : (shift a).Valid := ha
  obtain ⟨_, _, hbij21, hpoly, hwf, _, _⟩ := lemma_21_core (shift a) ha'
  obtain ⟨hwf18, hN, hcard, hbij18, hher⟩ := lemma_18_core _ hwf
  have hcount := residue_formula_count (shift a) ha'
  have e1 : assignments (latticeFormula a) ≃ candidateVectors a := by
    rw [latticeFormula_eq]
    refine hbij18.some.trans ?_
    rw [← hpoly]
    exact hbij21.some.trans (candEquiv a ha.2.2.1)
  refine ⟨hwf18, hcard, ⟨e1⟩, fun hthin => ⟨?_, ?_⟩, ?_⟩
  · rw [latticeFormula_eq]
    apply hher
    rw [← hpoly]
    exact proposition_24 (shift a) ha' hthin
  · have := candidate_subsingleton a ha hthin
    exact e1.subsingleton
  · rw [latticeFormula_eq]
    have : formulaBound (shift a) = formulaBound a := rfl
    omega
end ChvatalOneHard398.SAT.P16Glue

open ChvatalOneHard398.SAT

theorem solution :
    PolyTime encParams encFormula latticeFormula ∧
    ∀ a : Params, a.Valid →
      (latticeFormula a).WellFormed ∧
      (∀ T ∈ (latticeFormula a).clauses, T.card ≤ 3) ∧
      Nonempty (assignments (latticeFormula a) ≃ candidateVectors a) ∧
      (IsThin a → hereditaryRankOne (satPolytope (latticeFormula a)) ∧
        Subsingleton (assignments (latticeFormula a))) ∧
      (latticeFormula a).N ≤ formulaBound a :=
  ChvatalOneHard398.SAT.P16Glue.proposition_16_glue
