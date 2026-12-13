-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactCauchyProbabilityDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:00:13.166924+00:00
-- url     : https://prove2.me/submissions/1b35dd02-c463-470b-8095-c4257d209b85

import Mathlib
import Theorems.hex_b6.hex_ac.Thm_RefractedLevy2010_Bridges_summableIncrementsUniformLimit

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem solution {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    (F : ℕ → Ω → A → E) (S : A → ℕ)
    (hProb : ∀ k : ℕ, ∀ e p : ℝ, 0<e → 0<p →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        P {ω | ∃ x, S x ≤ k ∧ e < dist (F n ω x) (F m ω x)} ≤ ENNReal.ofReal p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∃ f : A → E, (∀ x,Tendsto (fun n => F (φ n) ω x) atTop (𝓝 (f x))) ∧
        ∀ k : ℕ,TendstoUniformlyOn (fun n => F (φ n) ω) f atTop {x | S x ≤ k} := by
  let d (n : ℕ) := (1/2:ℝ)^n
  have hd (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hD0 := fun k => hProb k (d k) (d k) (hd k) (hd k)
  choose N hN using hD0
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k z => max (N (k+1)) (z+1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun k => by
    change φ k < max (N (k+1)) (φ k+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have hφN (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  let Bad (n : ℕ) := {ω | ∃ x, S x ≤ n ∧ d n < dist (F (φ n) ω x) (F (φ (n+1)) ω x)}
  have hP (n : ℕ) : P (Bad n) ≤ (1/2:ℝ≥0∞)^n := by
    have h := hN n (φ n) (hφN n) (φ (n+1)) ((hφN n).trans (hφ.monotone (Nat.le_succ n)))
    have H : ENNReal.ofReal (d n) = (1/2:ℝ≥0∞)^n := by
      rw [show d n=(1/2:ℝ)^n from rfl,ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    exact H ▸ h
  have hSum : (∑' n,P (Bad n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hP)
    rw [ENNReal.tsum_geometric]
    norm_num
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_eventually_notMem hSum] with ω hω
  refine RefractedLevy2010.Bridges.summableIncrementsUniformLimit (fun n => F (φ n) ω) S d
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  intro k
  filter_upwards [hω,eventually_ge_atTop k] with n hn hk x hx
  exact le_of_not_gt (fun lt => hn ⟨x,hx.trans hk,lt⟩)
