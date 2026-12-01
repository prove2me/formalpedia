-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedSurvivalNeTopMemV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:37:11.050629+00:00
-- url     : https://prove2.me/submissions/d478b256-d735-42c1-93bb-a956775111f1

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal)
    (hT : IsStopTime F T) :
    @MeasurableSet Omega (InformationAtStop F T) {w : Omega | T w ≠ ⊤} := by
  have hmem : {w : Omega | T w ≠ ⊤} ∈
      {A : Set Omega | ∀ t : NNReal,
        @MeasurableSet Omega (F t) (A ∩ {omega | T omega ≤ (t : WithTop NNReal)})} := by
    intro t
    have heq : ({w : Omega | T w ≠ ⊤} ∩ {w : Omega | T w ≤ (t : WithTop NNReal)}) =
        {w : Omega | T w ≤ (t : WithTop NNReal)} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, hle⟩
        exact hle
      · intro hle
        refine ⟨?_, hle⟩
        intro htop
        rw [htop] at hle
        have hlt : (t : WithTop NNReal) < ⊤ := WithTop.coe_lt_top _
        exact (not_le_of_gt hlt) hle
    rw [heq]
    exact hT t
  exact MeasurableSpace.measurableSet_generateFrom hmem
