-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_root_iff_supercritical
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:08:58.340008+00:00
-- url     : https://prove2.me/submissions/f65895ca-e25f-41f1-82fd-f006a0018c6f

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_1e.hex_ad.Thm_Kyprianou_Ch10_Grey_negative_between_zero_and_positive_root
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) :
    (0 < Progeny.rightmostRoot (Mechanism.psi T)) ↔
      SupercriticalMechanism (Mechanism.psi T) := by
  obtain ⟨r,hr,hroot,hpos⟩ := largest_mechanism_root_exists_and_tail_positive T hk hg
  rw [hroot, ENNReal.coe_pos, supercritical_iff_negative_mechanism_value T hk]
  constructor
  · intro hp
    exact ⟨r / 2, by positivity, negative_between_zero_and_positive_root T hk hg r hp hr⟩
  · rintro ⟨θ,hθ,hneg⟩
    have hl : θ ≤ r := by
      by_contra! h
      exact (not_lt_of_ge (hpos θ h).le) hneg
    exact hθ.trans_le hl
