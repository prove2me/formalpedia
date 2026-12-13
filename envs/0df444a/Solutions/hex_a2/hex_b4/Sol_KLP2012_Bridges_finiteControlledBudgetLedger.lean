-- Prove2me | solution 1 for KLP2012.Bridges.finiteControlledBudgetLedger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:59.729978+00:00
-- url     : https://prove2.me/submissions/44729cb5-d657-47c1-8dbe-1fe2122d0a1f

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (F C : ℕ → Ω → ℝ) (k : Ω → ℕ) (e : ℕ → ℝ) (v : ℝ)
    (h0 : ∀ ω,F 0 ω=v)
    (hPos : ∀ i ω,0≤F i ω)
    (hV : Integrable (fun _ : Ω=>v) P)
    (hF : ∀ i≤n, Integrable (fun ω=>F (min i (k ω)) ω) P)
    (hC : ∀ i<n,Integrable (fun ω=>if i<k ω then C i ω else 0) P)
    (hStep : ∀ i<n,
      (∫ ω, (F (min (i+1) (k ω)) ω-F (min i (k ω)) ω)+
        (if i<k ω then C i ω else 0) ∂P) ≤ e i) :
    (∫ ω, ∑ i ∈ Finset.range n, (if i<k ω then C i ω else 0) ∂P)
      ≤ (∫ _ : Ω,v ∂P)+∑ i ∈ Finset.range n,e i := by
  let D (i : ℕ) (ω : Ω) := F (min (i+1) (k ω)) ω-F (min i (k ω)) ω
  let B (i : ℕ) (ω : Ω) := if i<k ω then C i ω else 0
  have hDI (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (D i) P :=
    (hF (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).sub (hF i (Finset.mem_range.mp hi).le)
  have hBI (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (B i) P :=
    hC i (Finset.mem_range.mp hi)
  have hS := Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>hStep i (Finset.mem_range.mp hi))
  change (∑ i ∈ Finset.range n,(∫ ω,D i ω+B i ω ∂P))≤_ at hS
  have hFunc (ω : Ω) :
      (∑ i ∈ Finset.range n,(D i ω+B i ω))=
        F (min n (k ω)) ω-v+(∑ i ∈ Finset.range n,B i ω) := by
    rw [Finset.sum_add_distrib]
    dsimp only [D]
    have hTel (m : ℕ) : (∑ i ∈ Finset.range m,
        (F (min (i+1) (k ω)) ω-F (min i (k ω)) ω)) = F (min m (k ω)) ω-v := by
      induction m with
      | zero => simp [h0]
      | succ j hj => rw [Finset.sum_range_succ,hj]; ring
    rw [hTel]
  have hMath : (∫ ω,F (min n (k ω)) ω-v+(∑ i ∈ Finset.range n,B i ω) ∂P) ≤
      ∑ i ∈ Finset.range n,e i := by
    rw [←integral_congr_ae (ae_of_all P hFunc),integral_finsetSum]
    · exact hS
    · exact fun i hi=>(hDI i hi).add (hBI i hi)
  have ht : Integrable (fun ω=>F (min n (k ω)) ω-v) P := (hF n le_rfl).sub hV
  rw [integral_add ht (integrable_finsetSum _ hBI),integral_sub (hF n le_rfl) hV] at hMath
  have hp : 0≤∫ ω,F (min n (k ω)) ω ∂P := integral_nonneg (fun ω=>hPos _ ω)
  change (∫ ω, ∑ i ∈ Finset.range n,B i ω ∂P)≤_
  linarith
