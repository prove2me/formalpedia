-- Prove2me | solution 1 for bivariatePairIndependentIncrementsInsertZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:29:54.774879+00:00
-- url     : https://prove2.me/submissions/7a724da5-0c05-4240-b6b3-fc047d72155b

import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Definitions.hex_9a.hex_4d.Def_Kyprianou_Ch06_FinCompressionIndexHelpers
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
private theorem bivariate_iIndepFun_of_delete_constant
    {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (f : ι → Ω → (ℝ × ℝ)) (k : ι)
    (hconst : f k = fun _ => 0)
    (hrest : ∀ (S : Finset ι), k ∉ S →
      ∀ (A : ι → Set (ℝ × ℝ)), (∀ i ∈ S, MeasurableSet (A i)) →
      P (⋂ i ∈ S, f i ⁻¹' A i) =
        ∏ i ∈ S, P (f i ⁻¹' A i)) :
    ProbabilityTheory.iIndepFun f P := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  by_cases hk : k ∈ S
  · have hS : S = insert k (S.erase k) := (Finset.insert_erase hk).symm
    have hnot : k ∉ S.erase k := by simp
    have hrect := hrest (S.erase k) hnot A (by
      intro i hi
      exact hA i (Finset.mem_of_mem_erase hi))
    rw [hS, Finset.prod_insert hnot]
    have hinter :
        (⋂ i ∈ insert k (S.erase k), f i ⁻¹' A i) =
          (f k ⁻¹' A k) ∩ (⋂ i ∈ S.erase k, f i ⁻¹' A i) := by
      ext ω
      simp [Finset.mem_insert]
    rw [hinter]
    by_cases hv : (0 : (ℝ × ℝ)) ∈ A k
    · have hfull : f k ⁻¹' A k = (Set.univ : Set Ω) := by
        ext ω
        simp [hconst, hv]
      rw [hfull, Set.univ_inter, hrect]
      simp [hfull, hprob]
    · have hempty : f k ⁻¹' A k = (∅ : Set Ω) := by
        ext ω
        simp [hconst, hv]
      rw [hempty, Set.empty_inter, measure_empty]
      simp [hempty]
  · exact hrest S hk A hA

private theorem bivariate_iIndepFun_of_delete_const_subtype
    {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (f : ι → Ω → (ℝ × ℝ)) (k : ι)
    (hconst : f k = fun _ => 0)
    (haway : ProbabilityTheory.iIndepFun
      (fun j : {j : ι // j ≠ k} => f j.val) P) :
    ProbabilityTheory.iIndepFun f P := by
  apply bivariate_iIndepFun_of_delete_constant P hprob f k hconst
  intro S hk A hA
  have hinj : Function.Injective
      (fun j : S => (⟨j.val, by intro heq; exact hk (heq ▸ j.property)⟩ : {j : ι // j ≠ k})) := by
    intro a b hab
    have hv : a.val = b.val :=
      congrArg (fun j : {j : ι // j ≠ k} => j.val) hab
    exact Subtype.ext hv
  have hS : ProbabilityTheory.iIndepFun (fun j : S => f j.val) P := by
    convert haway.precomp hinj using 1
  have hrect := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hS)
    Finset.univ (sets := fun j : S => A j.val) (by
      intro j _
      exact hA j.val j.property)
  have hset : (⋂ i ∈ S, f i ⁻¹' A i) =
      (⋂ j : S, f j.val ⁻¹' A j.val) := by
    ext ω
    simp
  rw [← Finset.prod_coe_sort, hset]
  simpa using hrect

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (n : Nat) (f : Fin (n + 1) → Ω → (ℝ × ℝ))
    (g : Fin n → Ω → (ℝ × ℝ)) (k : Fin (n + 1))
    (hzero : f k = fun _ => 0)
    (hrel : ∀ j : Fin n, f (k.succAbove j) = g j)
    (hInd : ProbabilityTheory.iIndepFun g P) :
    ProbabilityTheory.iIndepFun f P := by
  classical
  let emb : Fin n → {j : Fin (n + 1) // j ≠ k} :=
    fun j => ⟨k.succAbove j, Fin.succAbove_ne k j⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    apply (k.succAboveOrderEmb).injective
    exact congrArg Subtype.val hab
  have hsurj : Function.Surjective emb := by
    intro j
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq j.property
    exact ⟨i, Subtype.ext hi⟩
  let E : Fin n ≃ {j : Fin (n + 1) // j ≠ k} :=
    Equiv.ofBijective emb ⟨hinj, hsurj⟩
  have haway : ProbabilityTheory.iIndepFun
      (fun j : {j : Fin (n + 1) // j ≠ k} => f j.val) P := by
    have hf := hInd.precomp E.symm.injective
    convert hf using 1
    funext j
    have hj : k.succAbove (E.symm j) = j.val := by
      exact congrArg Subtype.val (E.apply_symm_apply j)
    rw [← hj, hrel]
  exact bivariate_iIndepFun_of_delete_const_subtype P hprob f k hzero haway

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal
