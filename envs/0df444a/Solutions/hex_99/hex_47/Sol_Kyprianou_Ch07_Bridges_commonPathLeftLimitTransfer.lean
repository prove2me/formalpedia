-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.commonPathLeftLimitTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:05:45.373833+00:00
-- url     : https://prove2.me/submissions/a30413fa-a219-4709-97f6-f9e19dbe26dd

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X Y Z : NNReal → Omega → Real)
    (hEq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Z) :
    Kyprianou.Ch05.IsLeftLimitVersion P Y Z := by
  unfold Kyprianou.Ch05.IsLeftLimitVersion at *
  filter_upwards [hEq, hLeft] with w hw hz
  intro t ht
  have he : (fun s : NNReal => Y s w) = (fun s : NNReal => X s w) :=
    funext hw
  rw [he]
  exact hz t ht
