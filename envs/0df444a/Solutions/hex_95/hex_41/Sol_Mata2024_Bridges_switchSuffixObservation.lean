-- Prove2me | solution 1 for Mata2024.Bridges.switchSuffixObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:40:56.319166+00:00
-- url     : https://prove2.me/submissions/f1074a08-b828-4733-b537-88da435e184c

import Theorems.hex_d7.hex_cc.Thm_Mata2024_Bridges_rawSwitchObservation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    ∃ V : ℝ≥0×U→ℝ×E, Measurable V ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,P 0 ω) = (S.X t ω,S.H t ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        V (t,P 1 ω) = (S.X (S.hold 0 ω+t) ω -
          (S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω),S.H (S.hold 0 ω+t) ω)) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let P (n : ℕ) (ω : Ω) : U :=
    (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
      fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rawSwitchObservation hS.2.1 j
  let state (p : U) (n : ℕ) := if n = 0 then j else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
  let mark (p : U) (n : ℕ) :=
    if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
  let τ (p : U) (n : ℕ) := ∑ k ∈ Finset.range n,hold p k
  have H := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H
  have hExpr (ω : Ω) (m : ℕ) (hj : S.state m ω = j)
      (hne : ∀ n, S.state (n+1) ω ≠ S.state n ω)
      (hC : ∀ n j, IsCadlag (S.driver (n,j) ω)) :
      ∀ (t : ℝ≥0) (n : ℕ), τ (P m ω) n ≤ t → t < τ (P m ω) (n+1) →
        V (t,P m ω) =
          ((∑ k ∈ Finset.range n,(S.driver (m+k,S.state (m+k) ω) ω (S.hold (m+k) ω) +
              S.mark (m+k,S.state (m+k) ω,S.state (m+k+1) ω) ω)) +
            S.driver (m+n,S.state (m+n) ω) ω (t-τ (P m ω) n),S.state (m+n) ω) := by
    have hs (n : ℕ) : state (P m ω) n = S.state (m+n) ω := by
      cases n with
      | zero => simpa [state] using hj.symm
      | succ n => rfl
    have hd (n : ℕ) : drv (P m ω) n = S.driver (m+n,S.state (m+n) ω) ω := by
      unfold drv
      rw [hs]
      change S.driver (n+m,S.state (m+n) ω) ω = _
      rw [Nat.add_comm n m]
    have hM (n : ℕ) : mark (P m ω) n = S.mark (m+n,S.state (m+n) ω,S.state (m+n+1) ω) ω := by
      unfold mark
      rw [hs,hs]
      have h := (hne (m+n)).symm
      rw [show m+(n+1)=m+n+1 by omega,dif_pos h]
      simp only [P,Nat.add_comm n m]
    have hWd (n : ℕ) : ∀ t, ContinuousWithinAt (drv (P m ω) n) (Ici t) t := by
      rw [hd]; exact fun t => (hC (m+n) (S.state (m+n) ω) t).1
    intro t n hl hu
    have hv := hV (P m ω) hWd t n hl hu
    change V (t,P m ω) =
      ((∑ k ∈ Finset.range n,(drv (P m ω) k (hold (P m ω) k)+mark (P m ω) k))+
        drv (P m ω) n (t-τ (P m ω) n),state (P m ω) n) at hv
    simpa only [hd,hM,hs,hold,P] using hv
  refine ⟨V,hmV,?_,?_⟩
  · filter_upwards [hSteps j,hCad j,Mata2024.Bridges.switchEpochBracket S hS j] with ω ho hc hB
    intro t
    let n := segmentIndex S t ω
    have hb := (hB.2.2.2.2 t n).mp rfl
    have ht (n : ℕ) : τ (P 0 ω) n = epoch S n ω := by simp [τ,P,hold,epoch]
    have H := hExpr ω 0 ho.1 (fun n => (ho.2.1 n).2) (fun n j => (hc n j).2) t n
      (by rw [ht]; exact hb.1) (by rw [ht]; exact hb.2)
    rw [ht] at H
    rw [(ho.2.2.2 t).1,(ho.2.2.2 t).2]
    simpa only [P,Nat.zero_add,concatenated,n] using H
  · filter_upwards [hSteps i,hCad i,Mata2024.Bridges.switchEpochBracket S hS i] with ω ho hc hB
    intro hj t
    let T := S.hold 0 ω
    let m := segmentIndex S (T+t) ω
    have h₀ : m ≠ 0 := by
      intro hm
      have hh := (hB.2.2.2.2 (T+t) 0).mp hm
      have ht : epoch S 1 ω = T := by simp [epoch,T]
      rw [ht] at hh
      exact hh.2.not_ge (le_self_add)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h₀
    have hτ (k : ℕ) : epoch S (k+1) ω = T+τ (P 1 ω) k := by
      unfold epoch τ
      rw [Finset.sum_range_succ']
      simp only [T,P,hold,Nat.add_comm,add_comm]
    have hBracket := (hB.2.2.2.2 (T+t) (n+1)).mp hn
    rw [hτ n,hτ (n+1)] at hBracket
    have H := hExpr ω 1 hj (fun n => (ho.2.1 n).2) (fun n j => (hc n j).2) t n
      (le_of_add_le_add_left hBracket.1) (lt_of_add_lt_add_left hBracket.2)
    rw [(ho.2.2.2 (T+t)).1,(ho.2.2.2 (T+t)).2]
    unfold concatenated
    change _ = (((∑ k ∈ Finset.range m,(S.driver (k,S.state k ω) ω (S.hold k ω) +
        S.mark (k,S.state k ω,S.state (k+1) ω) ω)) +
      S.driver (m,S.state m ω) ω (T+t-epoch S m ω)) -
        (S.driver (0,i) ω T+S.mark (0,i,j) ω),S.state m ω)
    rw [hn,Finset.sum_range_succ',ho.1,hj,hτ n,add_tsub_add_eq_tsub_left]
    rw [H]
    congr 1
    all_goals simp [Nat.succ_eq_add_one,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,T] <;> ring
