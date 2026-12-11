-- Prove2me | solution 1 for Mata2024.Bridges.equalMeshDrawdownPositiveOfLowerRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:02.848064+00:00
-- url     : https://prove2.me/submissions/c9bfce2c-c50e-4d6c-a1ff-a417c0740f00

import Theorems.hex_3b.hex_19.Thm_Mata2024_Bridges_equalMeshDrawdownStrictReversal
import Theorems.hex_f4.hex_8a.Thm_Mata2024_Bridges_equalMeshNegativeGridCoverage
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0)
    (D : ℝ≥0→Ω→ℝ) (hmD : ∀ t, Measurable (D t))
    (hD : ∀ᵐ ω ∂P, ∀ t,D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ ω ∂P, 0 < D T ω := by
  let B (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
    M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
  let A (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
    M.X T ω-M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
  let C : Set Ω := {ω | 0 < D T ω}
  have e (m : ℕ) : ((2^m:ℕ):ℝ≥0)*(T/(2:ℝ≥0)^m) = T := by
    apply NNReal.coe_injective
    push_cast
    field_simp
  have eAB (m : ℕ) : P (A m) = P (B m) := by
    have H := Mata2024.Bridges.equalMeshDrawdownStrictReversal M (2^m) (T/(2:ℝ≥0)^m) 0
    simpa only [e,A,B] using H
  have hM : 1 ≤ P C := by
    rw [← (Mata2024.Bridges.equalMeshNegativeGridCoverage M hReg T hT).2.2]
    apply iSup_le
    intro m
    rw [← eAB]
    apply measure_mono_ae
    filter_upwards [hD,M.levy.cadlag_ae] with ω ho hc hw
    obtain ⟨k,hk⟩ := hw
    have hkT : (k.val:ℝ≥0)*(T/(2:ℝ≥0)^m) ≤ T := by
      have hN : (k.val:ℝ≥0) ≤ ((2^m:ℕ):ℝ≥0) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact (mul_le_mul_of_nonneg_right hN (show 0 ≤ T/(2:ℝ≥0)^m from bot_le)).trans_eq (e m)
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc (congrFun M.levy.start_zero ω)
    change 0 < D T ω
    rw [ho T]
    exact sub_pos.mpr ((sub_neg.mp hk).trans_le (((H.2.1 _).1).trans (H.1 hkT)))
  have h : P C = 1 := le_antisymm prob_le_one hM
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hmD T))).mpr h
