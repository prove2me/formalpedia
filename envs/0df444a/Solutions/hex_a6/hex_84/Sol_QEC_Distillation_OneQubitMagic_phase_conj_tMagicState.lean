-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.phase_conj_tMagicState
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T12:07:15.257464+00:00
-- url     : https://prove2.me/submissions/b5cf5a83-8ec8-4fd8-88e6-5fdc4fc3924c

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
import Theorems.hex_2f.hex_d3.Thm_QEC_Distillation_OneQubitMagic_phase_conj_tProjector
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


section
noncomputable section
namespace QEC
namespace Distillation
namespace OneQubitMagic
open Semantics Semantics.Qubit
private theorem densityOperator_ext {rho sigma : DensityOperator QubitSpace}
    (h : rho.toOperator = sigma.toOperator) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl
end OneQubitMagic
end Distillation
end QEC
end
end

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution (d : TDirection) :
    phaseTransport.conjDensity (tMagicStateOfDirection d) =
      tMagicStateOfDirection (phaseClifford • d) := by
  apply densityOperator_ext
  rw [UnitaryTransport.conjDensity_toOperator]
  change phaseTransport.conjOperator (tProjector d) =
    tProjector (phaseClifford • d)
  exact phase_conj_tProjector d
end QEC.Distillation.OneQubitMagic
