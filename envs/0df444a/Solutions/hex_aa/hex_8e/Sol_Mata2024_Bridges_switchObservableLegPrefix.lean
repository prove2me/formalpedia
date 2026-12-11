-- Prove2me | solution 1 for Mata2024.Bridges.switchObservableLegPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:03.550539+00:00
-- url     : https://prove2.me/submissions/dc6f003c-67b8-4967-a772-3967ac2f03c5

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (b : E → ℝ) :
    ∀ᵐ ω ∂S.Pmap i,
      let ep (n : ℕ) := epoch S n ω
      let τ (n : ℕ) := min t (ep n)
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let n := segmentIndex S t ω
      (∀ j ≤ n, τ j = ep j ∧ S.H (τ j) ω = J j ∧
        ∀ u : ℝ≥0, τ j+u ≤ t → u < S.hold j ω →
        S.X (min t (τ j+u)) ω-S.X (τ j) ω = W j u) ∧
      (t-τ n < S.hold n ω ∧ τ n+(t-τ n) = t) ∧
      ∀ j < n, τ (j+1)-τ j = S.hold j ω ∧
        S.X (τ (j+1)) ω-S.X (τ j) ω = W j (S.hold j ω)+S.mark (j,J j,J (j+1)) ω := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,hPath,_,hCad,_,_,_,_⟩ := H
  filter_upwards [hPath i,hCad i,Mata2024.Bridges.switchEpochBracket S hS i] with ω hp hc hE
  dsimp only
  let ep (j : ℕ) := epoch S j ω
  let τ (j : ℕ) := min t (ep j)
  let J (j : ℕ) := S.state j ω
  let W (j : ℕ) := S.driver (j,J j) ω
  let n := segmentIndex S t ω
  let A (j : ℕ) := ∑ k ∈ Finset.range j,(W k (S.hold k ω)+S.mark (k,J k,J (k+1)) ω)
  have hep (j : ℕ) : ep (j+1) = ep j+S.hold j ω := Finset.sum_range_succ _ _
  have hN := (hE.2.2.2.2 t n).mp rfl
  have hτ (j : ℕ) (hj : j ≤ n) : τ j = ep j :=
    min_eq_right ((hE.1.monotone hj).trans hN.1)
  have hSeg (j : ℕ) (u : ℝ≥0) (hl : ep j ≤ u) (hh : u < ep (j+1)) :
      S.H u ω = J j ∧ S.X u ω = A j+W j (u-ep j) := by
    have hIdx := (hE.2.2.2.2 u j).mpr ⟨hl,hh⟩
    refine ⟨?_,?_⟩
    · simpa only [hIdx] using (hp.2.2.2 u).1
    · rw [(hp.2.2.2 u).2]
      simp only [concatenated,hIdx,A,W,J,ep]
  have hAt (j : ℕ) : S.H (ep j) ω = J j ∧ S.X (ep j) ω = A j := by
    have H := hSeg j (ep j) le_rfl (hE.1 (Nat.lt_succ_self j))
    simpa only [tsub_self,show W j 0 = 0 from (hc j (J j)).1,add_zero] using H
  refine ⟨?_,?_,?_⟩
  · intro j hj
    refine ⟨hτ j hj,by
      change S.H (τ j) ω = J j
      rw [hτ j hj]
      exact (hAt j).1,?_⟩
    intro u hu hb'
    change τ j+u ≤ t at hu
    change S.X (min t (τ j+u)) ω-S.X (τ j) ω = W j u
    have hum : min t (ep j+u) = ep j+u := by
      apply min_eq_right
      simpa only [hτ j hj] using hu
    rw [hτ j hj,hum,(hAt j).2]
    have H := hSeg j (ep j+u) (le_self_add) (by rw [hep]; exact add_lt_add_right hb' _)
    rw [H.2,add_comm (ep j) u,add_tsub_cancel_right,add_sub_cancel_left]
  · change t-τ n < S.hold n ω ∧ τ n+(t-τ n) = t
    rw [hτ n le_rfl]
    have ht := tsub_add_cancel_of_le hN.1
    have hT : t-ep n < S.hold n ω := by
      by_contra! h
      have hN₂ : t < ep (n+1) := hN.2
      rw [hep] at hN₂
      exact hN₂.not_ge ((show ep n + S.hold n ω ≤ ep n+(t-ep n) from add_le_add_right h _).trans
        (by rw [add_comm,ht]))
    exact ⟨hT,by rw [add_comm,ht]⟩
  · intro j hj
    change τ (j+1)-τ j = S.hold j ω ∧ S.X (τ (j+1)) ω-S.X (τ j) ω = W j (S.hold j ω)+S.mark (j,J j,J (j+1)) ω
    rw [hτ (j+1) (Nat.succ_le_iff.mpr hj),hτ j hj.le,(hAt _).2,(hAt _).2]
    constructor
    · rw [hep,add_comm,add_tsub_cancel_right]
    · rw [show A (j+1) = A j+(W j (S.hold j ω)+S.mark (j,J j,J (j+1)) ω) by
        exact Finset.sum_range_succ _ _]
      ring
