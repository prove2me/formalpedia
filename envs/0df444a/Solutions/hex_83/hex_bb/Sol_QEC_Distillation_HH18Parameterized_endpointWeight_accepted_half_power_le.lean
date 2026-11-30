-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.endpointWeight_accepted_half_power_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T04:41:24.197757+00:00
-- url     : https://prove2.me/submissions/352a54b1-faf8-4173-8dd6-6daa8ab73bbe

import Definitions.hex_bc.hex_98.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PhysicalEndpoint
import Definitions.hex_bc.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SuccessResidual
import Theorems.hex_ee.hex_6c.Thm_QEC_Distillation_HH18Parameterized_acceptedBernoulliMass_half_power_le
import Theorems.hex_d4.hex_05.Thm_QEC_Distillation_HH18Parameterized_endpointWeight_accepted_eq_acceptedBernoulliMass


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instSuccessClassicalDecidable
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate) :
    (1 / 2 : ℝ) ^ physicalInputCount m w ≤
      endpointWeight h hdegree (noisyResources m w epsilon) .accepted := by
  rw [endpointWeight_accepted_eq_acceptedBernoulliMass h hdegree epsilon]
  exact acceptedBernoulliMass_half_power_le h epsilon
end QEC.Distillation.HH18Parameterized
