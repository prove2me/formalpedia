-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonScaledUniformMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:41.184307+00:00
-- url     : https://prove2.me/submissions/a09a47e5-78ea-4578-853a-08d393a4f0a7

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_56.hex_4c.Thm_RefractedLevy2010_Bridges_poissonMeshErrorVanishes
import Theorems.hex_ae.hex_6a.Thm_RefractedLevy2010_Bridges_poissonInterpolationDeviation
import Theorems.hex_51.hex_73.Thm_RefractedLevy2010_Bridges_poissonUnitCellExponentialMoment

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped ENNReal NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1) :
    let Z (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      (N ω ((n:ℝ)^2*t)-(n:ℝ)^2*t)/(n:ℝ)
    let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      let u := (n:ℝ)^2*t
      let k : ℝ := (⌊u⌋₊ : ℕ)
      let s := u-k
      ((1-s)*(N ω k-k)+s*(N ω (k+1)-(k+1)))/(n:ℝ)
    ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε < supDist (Z n ω) (L n ω) t}) atTop (𝓝 0) := by
  intro Z L t ht ε hε
  let C (j : ℕ) (ω : Ω) := N ω ((j:ℝ)+1)-N ω j
  let T : ℕ := ⌈t⌉₊
  have hT : t ≤ T := Nat.le_ceil _
  let M : ℝ := Real.exp (Real.exp 1-1)
  have hExp (j : ℕ) : Integrable (fun ω => Real.exp (C j ω)) P ∧
      (∫ ω,Real.exp (C j ω) ∂P) ≤ M := by
    obtain ⟨H,H'⟩ := RefractedLevy2010.Bridges.poissonUnitCellExponentialMoment P N hN j
    exact ⟨H,H'.le⟩
  have hQ := RefractedLevy2010.Bridges.poissonMeshErrorVanishes P C
    (fun j => (hN.meas _).sub (hN.meas _)) M (Real.exp_pos _).le hExp T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply measure_mono
  intro ω hω
  by_contra H
  have hCell (j : ℕ) (hj : j<n^2*T+1) : C j ω ≤ ε*n := by
    exact (lt_of_not_ge fun he => H ⟨j,hj,he⟩).le
  change ENNReal.ofReal ε < supDist (Z n ω) (L n ω) t at hω
  apply hω.not_ge
  unfold supDist
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  simp only [Fin.sum_univ_one]
  apply ENNReal.ofReal_le_ofReal
  let u := (n:ℝ)^2*s
  let k := ⌊u⌋₊
  have hu0 : 0 ≤ u := mul_nonneg (sq_nonneg _) hs.1
  have hum : u ≤ ((n^2*T:ℕ):ℝ) := by
    dsimp [u]
    push_cast
    exact mul_le_mul_of_nonneg_left (hs.2.trans hT) (sq_nonneg _)
  have hk : k < n^2*T+1 := by
    have H : (k:ℝ) ≤ (n^2*T:ℕ) := (Nat.floor_le hu0).trans hum
    exact Nat.lt_succ_of_le (Nat.cast_le.mp H)
  have hD := RefractedLevy2010.Bridges.poissonInterpolationDeviation (N ω) (hN.mono ω) u hu0
  have H : |Z n ω s 0-L n ω s 0| ≤ C k ω/(n:ℝ) := by
    dsimp only [Z,L]
    rw [← sub_div,abs_div,abs_of_pos hn0]
    exact div_le_div_of_nonneg_right hD hn0.le
  exact H.trans ((div_le_iff₀ hn0).mpr (hCell k hk))
