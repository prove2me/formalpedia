-- Prove2me | solution 1 for Kyprianou.Ch10.Round33.concrete_mechanism_bundle
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T19:50:27.331185+00:00
-- url     : https://prove2.me/submissions/b3fe6068-5747-41eb-898f-615799c2ba29

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_de.hex_b0.Thm_Kyprianou_Ch10_Round33_concrete_supercritical_mechanism
import Theorems.hex_14.hex_59.Thm_Kyprianou_Ch10_Round33_concrete_grey_tail_finite

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)

namespace Kyprianou.Ch10.Round33
theorem bundle_from_witness_card :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      GreyAtInfinity T ∧
      SupercriticalMechanism (Mechanism.psi T) := by
  obtain ⟨T, hk, hpsi, hg, hsup⟩ :=
    Kyprianou.Ch10.Round33.concrete_supercritical_mechanism
  exact ⟨T, hk, hpsi, hg,
    Kyprianou.Ch10.Round33.concrete_grey_tail_finite T hk hpsi, hsup⟩

end Kyprianou.Ch10.Round33

theorem solution :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      GreyAtInfinity T ∧
      SupercriticalMechanism (Mechanism.psi T) := by
  exact Kyprianou.Ch10.Round33.bundle_from_witness_card
