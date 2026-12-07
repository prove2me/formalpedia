-- Prove2me | solution 1 for HighVarianceRM.demand_dominates_capacity
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:59:32.888755+00:00
-- url     : https://prove2.me/submissions/f2d7f187-d494-4a4d-8d00-761974c286be

import Mathlib

import Definitions.hex_df.hex_94.Def_HighVarianceRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_path {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (ω : Ω) (i : R) (n : ℕ) (hn : n ≤ T) :
    I.c i ≤ run.X ω n i + ∑ k : Fin T, if k.val < n then run.N i k ω else 0 := by
  classical
  induction n with
  | zero => simp [PolicyRun.X]
  | succ n ih =>
    have h : n < T := by omega
    let t : Fin T := ⟨n,h⟩
    have hs : (∑ k : Fin T, if k.val < n+1 then run.N i k ω else 0) =
        (∑ k : Fin T, if k.val < n then run.N i k ω else 0) + run.N i t ω := by
      have hsingle : (∑ k : Fin T, if k = t then run.N i k ω else 0) = run.N i t ω := by
        rw [Finset.sum_eq_single t (by intro k hk hkt; simp [hkt]) (by simp)]
        simp
      rw [← hsingle]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkt : k = t
      · subst k
        simp [t]
      · have hv : k.val ≠ n := fun he => hkt (Fin.ext he)
        by_cases hk : k.val < n
        · have hk' : k.val < n+1 := by omega
          simp [hk,hk',hkt]
        · have hk' : ¬ k.val < n+1 := by omega
          simp [hk,hk',hkt]
    have hstep : run.X ω n i ≤ run.X ω (n+1) i + run.N i t ω := by
      rw [PolicyRun.X]
      simp only [dif_pos h]
      by_cases ha : run.avail t (run.req t ω) ω = true ∧ I.Servable (run.X ω n) (run.req t ω)
      · rw [if_pos ha]
        by_cases hi : i ∈ I.A (run.req t ω)
        · simp [Instance.consume,PolicyRun.N,hi,ha.1,t] at *
          omega
        · have hi' : i ∉ I.A (run.req ⟨n,h⟩ ω) := hi
          simp [Instance.consume,hi']
      · rw [if_neg ha]
        omega
    rw [hs]
    have hh := ih (by omega)
    omega

#print axioms dom_path
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_indicators {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (i : R) :
    (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0 := by
  classical
  let g : J × (J → Bool) → ℕ := fun p => if i ∈ I.A p.1 ∧ p.2 p.1 = true then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have hslice (t : Fin T) : Measurable (fun ω => (run.req t ω, fun j => run.avail t j ω)) :=
    (run.measurable_req t).prodMk (measurable_pi_lambda _ (run.measurable_avail t))
  refine ⟨fun t => hg.comp (hslice t), run.indep_slices.comp (fun _ => g) (fun _ => hg), ?_, ?_⟩
  · intro t ω
    unfold PolicyRun.N
    split <;> simp
  · intro t
    let E (j : J) : Set Ω := if i ∈ I.A j then
      {ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true} else ∅
    have hE (j : J) : MeasurableSet (E j) := by
      by_cases hj : i ∈ I.A j
      · simp only [E,if_pos hj]
        exact ((run.measurable_req t) (measurableSet_singleton j)).inter
          ((run.measurable_avail t j) (measurableSet_singleton true))
      · simp [E,hj]
    have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) E := by
      intro a _ b _ hab
      apply Set.disjoint_left.mpr
      intro ω ha hb
      by_cases hia : i ∈ I.A a <;> by_cases hib : i ∈ I.A b <;>
        simp [E,hia,hib] at ha hb
      exact hab (ha.1.symm.trans hb.1)
    have hUnion : {ω | run.N i t ω = 1} = ⋃ j ∈ (Finset.univ : Finset J), E j := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_univ]
      unfold PolicyRun.N
      constructor
      · intro hh
        split at hh
        · rename_i h
          exact ⟨run.req t ω, by simp [E,h.1,h.2]⟩
        · omega
      · rintro ⟨j,hj⟩
        by_cases hi : i ∈ I.A j
        · simp [E,hi] at hj
          simp [hj.1,hi,hj.2]
        · simp [E,hi] at hj
    have hm (j : J) : P.real (E j) = θ * (if i ∈ I.A j then y t j else 0) := by
      by_cases hi : i ∈ I.A j
      · have hind := (run.indep_req_avail t).comp measurable_id (measurable_pi_apply j)
        have hprod := hind.measure_inter_preimage_eq_mul {j} {true}
          (measurableSet_singleton j) (measurableSet_singleton true)
        have hr : P.real ({ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true}) =
            P.real {ω | run.req t ω = j} * P.real {ω | run.avail t j ω = true} := by
          exact (congrArg ENNReal.toReal hprod).trans ENNReal.toReal_mul
        rw [show E j = _ from if_pos hi,hr,run.law_req,run.law_avail,if_pos hi]
        by_cases hz : I.lam t j = 0
        · have hyz : y t j = 0 := le_antisymm (hz ▸ hy.le_lam t j) (hy.nonneg t j)
          simp [hz,hyz]
        · field_simp
      · simp [E,hi]
    rw [hUnion,measureReal_biUnion_finset hdis (fun j _ => hE j),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hm j)

#print axioms dom_indicators
end HighVarianceRM

namespace HighVarianceRM

/-- **Demand dominates capacity consumption.** Bai et al., *Fluid Approximations for Revenue
Management under High-Variance Demand*, Management Science, doi:10.1287/mnsc.2023.4769, App. B,
display before Lemma B.1, p. 22.

For every resource `i`, the demand indicators `(N_it)_t` are measurable, independent and
`{0, 1}`-valued, with `P{N_it = 1} = θ ∑_j 1(i ∈ A_j) y_jt`; and for all `t`, `j`,
`P{∑_k N_ik < c_i ∀ i ∈ A_j} ≤ P{G_jt = 1}`.

**Formalization Note** The sum in the event runs over all `T` periods, as printed. `θ` ranges over
`[0, 1]` (the paper: `(0, 1)`) and `y` over feasible solutions (the paper: an optimal one).
Measurability is stated so that Lemma B.1 applies to `N`. -/
theorem demand_dominates_capacity_proof {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (run : PolicyRun I θ y P) :
    (∀ i : R, (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) ∧
    ∀ (t : Fin T) (j : J),
      P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} := by
  classical
  refine ⟨dom_indicators I hy run, ?_⟩
  intro t j
  apply measureReal_mono (h₂ := by finiteness)
  intro ω hω
  change I.Servable (run.X ω t) j
  intro i hi
  have hp := dom_path I run ω i t.val t.isLt.le
  have hsum : (∑ k : Fin T, if k.val < t.val then run.N i k ω else 0) ≤
      ∑ k : Fin T, run.N i k ω := by
    apply Finset.sum_le_sum
    intro k _
    split <;> omega
  have hlt : (∑ k, run.N i k ω) < I.c i := hω i hi
  omega


end HighVarianceRM

open MeasureTheory ProbabilityTheory HighVarianceRM
open scoped Classical

theorem solution {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (run : PolicyRun I θ y P) :
    (∀ i : R, (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) ∧
    ∀ (t : Fin T) (j : J),
      P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} :=
  demand_dominates_capacity_proof I hθ0 hθ1 hy run

#print axioms solution
