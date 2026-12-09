-- Prove2me | solution 1 for Noba2021.Bridges.liftedLowerBoundaryExitSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:57:27.006056+00:00
-- url     : https://prove2.me/submissions/ea080bea-7687-44e1-962e-3948f97f78c5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x l : ℝ) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    (phiUp M q a (x-l) ≤ phiUp M q (a-l) (x-l) ∧ phiUp M q (a-l) (x-l) ≤ phiUp M q a x) ∧
    (phiDown M q a x ≤ phiDown M q (a-l) (x-l) ∧ phiDown M q (a-l) (x-l) ≤ phiDown M q a (x-l)) := by
  let X (z : ℝ) (t : ℝ≥0) (ω : Ω) := z+M.X t ω
  let U (b z : ℝ) := firstAbove (X z) b
  let D (z : ℝ) := firstBelow (X z) 0
  have hU (ω : Ω) : U (a-l) (x-l) ω = U a x ω := by
    unfold U firstAbove
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by dsimp [X] at h ⊢; linarith,rfl⟩
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by dsimp [X] at h ⊢; linarith,rfl⟩
  have hU' (ω : Ω) : U (a-l) (x-l) ω ≤ U a (x-l) ω :=
    (Noba2021.Bridges.strictPassageOrder (X (x-l)) (X (x-l)) ω (a-l) a
      (by linarith) (fun _ => le_rfl)).1
  have hD (ω : Ω) : D (x-l) ω ≤ D x ω :=
    (Noba2021.Bridges.strictPassageOrder (X (x-l)) (X x) ω 0 0
      le_rfl (fun t => by dsimp [X]; linarith)).2
  have h := (Noba2021.Bridges.discountedTwoExitOrder q hq).2.2
  have I (b z : ℝ) := Noba2021.Bridges.exitPayoffIntegrable M q b z hq
  unfold phiUp phiDown
  refine ⟨⟨integral_mono (I a (x-l)).1 (I (a-l) (x-l)).1 (fun ω => ?_),
    integral_mono (I (a-l) (x-l)).1 (I a x).1 (fun ω => ?_)⟩,
    ⟨integral_mono (I a x).2 (I (a-l) (x-l)).2 (fun ω => ?_),
    integral_mono (I (a-l) (x-l)).2 (I a (x-l)).2 (fun ω => ?_)⟩⟩
  · exact h _ _ _ _ (hU' ω) le_rfl
  · exact h _ _ _ _ (hU ω).symm.le (hD ω)
  · exact h _ _ _ _ (hD ω) (hU ω).symm.le
  · exact h _ _ _ _ le_rfl (hU' ω)
