-- Prove2me | solution 1 for PI.LocMassTypU.bas_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:37:07.247855+00:00
-- url     : https://prove2.me/submissions/21928d93-6ad0-4b45-b735-72aa1f38101c

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Theorems.hex_00.hex_eb.Thm_PI_LocMassTypU_inclR_mem
import Theorems.hex_20.hex_67.Thm_PI_LocMassTypU_ib_int
import Theorems.hex_39.hex_d8.Thm_PI_LocMassTypU_bas_apply
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
attribute [local instance] LocMassOrdSF.finDim_FE
namespace PI.LocMassTypU
theorem _root_.solution (i : Fin (Module.finrank F E)) : bas (E := E) v i ∈ OEv (E := E) v := by
  rw [bas_apply]
  exact inclR_mem v ⟨_, ib_int i⟩
end PI.LocMassTypU
