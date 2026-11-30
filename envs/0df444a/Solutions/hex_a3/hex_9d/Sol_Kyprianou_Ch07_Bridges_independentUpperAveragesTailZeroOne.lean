-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.independentUpperAveragesTailZeroOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:16:41.868187+00:00
-- url     : https://prove2.me/submissions/dff4f60c-1a3a-41d6-b00b-ccd379e46ce7

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hPos : 0 < P {w | ∀ B : Real, ∀ N : Nat, ∃ n≥N,
      B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w}) :
    ∀ᵐ w ∂P,∀ B : Real,∀ N : Nat,∃ n≥N,
      B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w := by
  classical
  let m (i : Nat) := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace Real)
  let S (n : Nat) (w : Omega) := (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w
  let A : Set Omega := {w | ∀ B : Real,∀ N : Nat,∃ n≥N,B < S n w}
  let T (r n : Nat) (w : Omega) := (n:Real)⁻¹*∑ k ∈ Finset.Ico r n,X k w
  let D (r : Nat) : Set Omega := {w | ∀ b N : Nat,∃ n≥N,(b:Real)<T r n w}
  have hle (i : Nat) : m i ≤ m0 := (hm i).comap_le
  have hDiff (r n : Nat) (w : Omega) (hr : r≤n) (hn : 1≤n) :
      |S n w-T r n w|≤|∑ k ∈ Finset.range r,X k w| := by
    have hnr : (1:Real)≤(n:Real) := by exact_mod_cast hn
    have hnp : 0<(n:Real) := by linarith
    dsimp [S,T]
    rw [← Finset.sum_range_add_sum_Ico _ hr,mul_add,add_sub_cancel_right,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hnp.le)]
    calc
      _ ≤ 1*|∑ k ∈ Finset.range r,X k w| :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hnr) (abs_nonneg _)
      _ = _ := one_mul _
  have hEq (r : Nat) : A=D r := by
    ext w
    constructor
    · intro hw b N
      obtain ⟨n,hn,hx⟩ := hw ((b:Real)+|∑ k ∈ Finset.range r,X k w|)
        (max (max r N) 1)
      have hr : r≤n := (le_max_left r N).trans ((le_max_left _ _).trans hn)
      have hN : N≤n := (le_max_right r N).trans ((le_max_left _ _).trans hn)
      have h1 : 1≤n := (le_max_right _ _).trans hn
      refine ⟨n,hN,?_⟩
      have h := (le_abs_self (S n w-T r n w)).trans (hDiff r n w hr h1)
      linarith
    · intro hw B N
      obtain ⟨b,hb⟩ := exists_nat_ge (B+|∑ k ∈ Finset.range r,X k w|)
      obtain ⟨n,hn,hx⟩ := hw b (max (max r N) 1)
      have hr : r≤n := (le_max_left r N).trans ((le_max_left _ _).trans hn)
      have hN : N≤n := (le_max_right r N).trans ((le_max_left _ _).trans hn)
      have h1 : 1≤n := (le_max_right _ _).trans hn
      refine ⟨n,hN,?_⟩
      have h := (neg_le_abs (S n w-T r n w)).trans (hDiff r n w hr h1)
      linarith
  have hDm (r : Nat) : MeasurableSet[⨆ i ≥ r,m i] (D r) := by
    have hT (n : Nat) : Measurable[⨆ i ≥ r,m i] (T r n) := by
      apply Measurable.const_mul
      apply Finset.measurable_fun_sum
      intro k hk
      exact Measurable.of_comap_le
        (le_iSup_of_le k (le_iSup_of_le (Finset.mem_Ico.mp hk).1 le_rfl))
    rw [show D r=⋂ b : Nat,⋂ N : Nat,⋃ n≥N,{w | (b:Real)<T r n w} by
      ext w; simp [D]]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const (hT n)
  have hTail : MeasurableSet[limsup m atTop] A := by
    rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
    intro r
    rw [hEq r]
    exact hDm r
  have hOne : P A=1 := by
    rcases measure_zero_or_one_of_measurableSet_limsup_atTop hle hi.iIndep hTail with h|h
    · exact False.elim (hPos.not_ge (show P A≤0 from h.le))
    · exact h
  have hAm : MeasurableSet A := by
    rw [hEq 0]
    exact (show (⨆ i ≥ (0:Nat),m i) ≤ m0 from iSup_le fun i => iSup_le fun _ => hle i)
      _ (hDm 0)
  rw [← show (∀ᵐ w ∂P,w∈A) = (∀ᵐ w ∂P,∀ B : Real,∀ N : Nat,∃ n≥N,
    B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w) from rfl]
  rw [ae_iff]
  change P Aᶜ=0
  rw [measure_compl hAm (measure_ne_top _ _),measure_univ,hOne,tsub_self]
