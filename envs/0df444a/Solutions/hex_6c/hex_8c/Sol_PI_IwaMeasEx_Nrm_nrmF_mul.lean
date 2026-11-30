-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.nrmF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:20:08.133541+00:00
-- url     : https://prove2.me/submissions/32f5bd3c-40e9-4308-913c-c0e9010a916f

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_61.hex_f2.Thm_PI_IwaMeasEx_Nrm_nrmF_eq
import Theorems.hex_8f.hex_69.Thm_PI_IwaMeasEx_Nrm_FI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (u v : (AEf I)ˣ) : nrmF I (u * v) = nrmF I u * nrmF I v := by
  rw [nrmF_eq, nrmF_eq, nrmF_eq, FI_mul, map_mul, Rat.cast_mul, mul_inv]
end PI.IwaMeasEx.Nrm
