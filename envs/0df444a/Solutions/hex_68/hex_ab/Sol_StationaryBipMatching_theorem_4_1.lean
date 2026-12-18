-- Prove2me | solution 1 for StationaryBipMatching.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:23.314313+00:00
-- url     : https://prove2.me/submissions/6ce633f6-8191-4565-ade6-986434496284

import Theorems.hex_1d.hex_3f.Thm_StationaryBipMatching_offline_relaxation
import Theorems.hex_3b.hex_8a.Thm_StationaryBipMatching_alg3_implementation
import Theorems.hex_c4.hex_82.Thm_StationaryBipMatching_alg3_sharpened_bound

open StationaryBipMatching DynStochMatching.Reward

theorem solution : ∃ δ : ℝ, 0 < δ ∧ ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k),
      admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) ≥
        ((1 - 1 / Real.sqrt (Real.exp 1) + δ : ℝ) : EReal) * M.optOff := by
  obtain ⟨δ,hδ,boost⟩ := alg3_sharpened_bound
  obtain ⟨P,hP,implements⟩ := alg3_implementation
  refine ⟨δ,hδ,P,hP,?_⟩
  intro O m k M
  obtain ⟨x,hx,hadm,hgain⟩ := implements O m k M
  refine ⟨hadm,?_⟩
  have hopt : M.tlpOffValue ≤ (M.lpGain x : EReal) := by
    apply iSup_le
    intro y
    exact EReal.coe_le_coe_iff.mpr (hx.2 y.val y.property)
  have hs : 1 ≤ Real.sqrt (Real.exp 1) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simp)
  have hfactor : 0 ≤ 1 - 1 / Real.sqrt (Real.exp 1) + δ := by
    have := (div_le_one (by positivity : 0 < Real.sqrt (Real.exp 1))).mpr hs
    linarith
  rw [hgain]
  exact (mul_le_mul_of_nonneg_left ((offline_relaxation M).trans hopt)
    (EReal.coe_nonneg.mpr hfactor)).trans (by simpa [EReal.coe_mul] using boost m k M x hx)
