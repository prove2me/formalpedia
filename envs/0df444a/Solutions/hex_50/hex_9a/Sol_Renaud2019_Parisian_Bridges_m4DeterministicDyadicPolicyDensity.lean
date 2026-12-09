-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4DeterministicDyadicPolicyDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:45.561929+00:00
-- url     : https://prove2.me/submissions/e98d540c-88e9-4717-a906-935e35d3410b

import Theorems.hex_ff.hex_87.Thm_Renaud2019_Parisian_Bridges_m4GreedySampledGridPolicy
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_37.hex_1c.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridClockLimit
import Theorems.hex_80.hex_09.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridPaidLevelClock
import Theorems.hex_91.hex_c6.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridClockTruncationLimit
import Theorems.hex_1c.hex_b8.Thm_Renaud2019_Parisian_Bridges_m4OrderedGridRunningCashBound
import Theorems.hex_d4.hex_7f.Thm_Renaud2019_Parisian_Bridges_m4DyadicPhysicalGridHorizon
import Theorems.hex_fd.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4DelayedPolicyValueFatou
import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite deterministic dyadic grids approximate the actual objective of
every admissible history-dependent policy in the original filtration.
This is the zero-start density needed in the recovery-value lower bound. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    ∃ Dg : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, IsParisianPolicy L x (Dg n) ∧
        ∃ d : Fin (N n) → Ω → ℝ,
          (∀ i : Fin (N n), Measurable[(isStoppingTime_const 𝓕 (g n i)).measurableSpace] (d i)) ∧
          (∀ (i : Fin (N n)) ω, 0 ≤ d i ω) ∧
          ∀ t ω, Dg n t ω = ∑ i : Fin (N n), if g n i < t then d i ω else 0) ∧
      occupationPolicyValue L p q x D ≤ liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by
  dsimp only
  let N (n : ℕ) := (n+1)*(2:ℕ)^n
  let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
  let A (t : ℝ≥0) (ω : Ω) := rightLimit D t ω
  let R (t : ℝ≥0) (ω : Ω) := x+L.X t ω
  let B (n : ℕ) (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (A 0 ω) (R 0 ω)))
    (fun k a => max a (min (A (g n (k+1)) ω) (R (g n (k+1)) ω)))
  let d (n k : ℕ) (ω : Ω) := B n ω k - (if k = 0 then 0 else B n ω (k-1))
  let Dg (n : ℕ) (t : ℝ≥0) (ω : Ω) := ∑ i : Fin (N n), if g n i < t then d n i ω else 0
  have hg (n : ℕ) : StrictMono (g n) :=
    fun k j h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  have hDa (ω : Ω) {t s : ℝ≥0} (h : t < s) : A t ω ≤ D s ω :=
    csInf_le ⟨D t ω,fun y ⟨z,hz⟩ => hz ▸ hD.1.2.1 ω z.2.le⟩ ⟨⟨s,h⟩,rfl⟩
  have hMon (ω : Ω) : Monotone (fun t => A t ω) := by
    intro s t hst
    exact le_csInf (Set.range_nonempty _) (fun z ⟨u,hu⟩ => hu ▸ hDa ω (hst.trans_lt u.2))
  have hD0 (t : ℝ≥0) (ω : Ω) : 0 ≤ D t ω := by
    rw [←hD.1.1 ω]
    exact hD.1.2.1 ω zero_le
  have h0 (ω : Ω) : 0 ≤ A 0 ω :=
    le_csInf (Set.range_nonempty _) (fun z ⟨u,hu⟩ => hu ▸ hD0 u ω)
  have hArc (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => A s ω) (Ici t) t :=
    dividendStrategy_rightLimit_rightContinuous D hD.1 ω t
  have hFrc : 𝓕.rightCont = 𝓕 := by
    ext t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
    rfl
  have hA : Adapted 𝓕 A := by
    have H := dividendStrategy_rightLimit_adapted_rightCont D hD.1
    rw [hFrc] at H
    exact H
  have hR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => R s ω) (Ici t) t :=
    continuousWithinAt_const.add (L.rightCont ω t)
  have hF (ω : Ω) (t : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) (ht : y < A t ω) :
      ∃ s ≤ t, y < A s ω ∧ y < R s ω := by
    obtain ⟨s,hs,h1,h2⟩ := Bridges.m4AffordableRecordWitness L x D hD ω y hy t ht
    exact ⟨s,hs,h2,h1⟩
  have hData (n : ℕ) := Bridges.m4GreedySampledGridPolicy L x (fun k (_ : Ω) => g n k)
    (fun k => isStoppingTime_const 𝓕 (g n k)) (fun _ => hg n) A hA hMon h0 hArc (N n)
  have hGrid (n : ℕ) : IsParisianPolicy L x (Dg n) := by
    simpa only [Dg,d,B,R,g,Nat.cast_zero,zero_div] using (hData n).1
  have hMe (n : ℕ) (i : Fin (N n)) :
      Measurable[(isStoppingTime_const 𝓕 (g n i)).measurableSpace] (d n i) := by
    simpa only [d,B,R,g,Nat.cast_zero,zero_div] using (hData n).2.2.1 i
  have hPay (n : ℕ) (ω : Ω) :
      (∀ i, 0 ≤ d n i ω) ∧
      ∀ k, (∑ i ∈ Finset.range (k+1), d n i ω) = B n ω k ∧ B n ω k ≤ A (g n k) ω := by
    have hh := Bridges.m4GreedyGridPayments (fun k => A (g n k) ω) (fun k => R (g n k) ω)
      ((hMon ω).comp (hg n).monotone) (by simpa only [g,Nat.cast_zero,zero_div] using h0 ω)
    refine ⟨?_,?_⟩
    · intro k
      simpa only [d,B,g,Nat.cast_zero,zero_div] using (hh.1 k).1
    · intro k
      simpa only [d,B,g,Nat.cast_zero,zero_div] using hh.2 k
  have hDom (n : ℕ) (t : ℝ≥0) (ω : Ω) : Dg n t ω ≤ D t ω := by
    apply Bridges.m4OrderedGridRunningCashBound (g n) (hg n) (fun k => d n k ω) (N n) t (D t ω) (hD0 t ω)
    intro k _ h
    rw [((hPay n ω).2 k).1]
    exact (((hPay n ω).2 k).2).trans (hDa ω h)
  have hLevel (n : ℕ) (ω : Ω) (y : ℝ) (hy : 0 ≤ y) :
      (⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) =
        ⨅ (k : ℕ) (_ : k < N n ∧ y < B n ω k), (g n k : ℝ≥0∞) := by
    have HE := (Bridges.m4FinitePaymentRightLimit (N n) (fun i => (g n i:ℝ≥0∞))
      (fun i => d n i ω) (fun i => (hPay n ω).1 i)).2.2.2
    have he (t : ℝ≥0) : rightLimit (Dg n) t ω =
        ∑ k ∈ Finset.range (N n), if g n k ≤ t then d n k ω else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => if g n k ≤ t then d n k ω else 0)]
      simpa only [rightLimit,Dg,ENNReal.coe_lt_coe,ENNReal.coe_le_coe] using HE t
    simp_rw [he]
    exact Bridges.m4FiniteGridPaidLevelClock (g n) (hg n) (fun k => d n k ω) (B n ω)
      (N n) (fun k => ((hPay n ω).2 k).1) y hy
  have hLimit (ω : Ω) (y : ℝ) (hy : 0 < y) : Tendsto
      (fun n => ⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) atTop
      (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t ω), (t:ℝ≥0∞))) := by
    simp_rw [hLevel _ ω y hy.le]
    exact Bridges.m4FiniteGridClockTruncationLimit (fun n k => (g n k:ℝ≥0∞))
      (fun n k => y < B n ω k) N _ ((Bridges.m4GreedyGridClockLimit
        (fun t => A t ω) (fun t => R t ω) (hMon ω) (h0 ω) (hR ω) (hF ω)).2 y hy.le)
      Bridges.m4DyadicPhysicalGridHorizon
  exact ⟨Dg,fun n => ⟨hGrid n,fun i => d n i,hMe n,(fun i ω => (hPay n ω).1 i),fun _ _ => rfl⟩,
    Bridges.m4DelayedPolicyValueFatou L x p q hp D Dg hD hGrid hDom hLimit⟩
