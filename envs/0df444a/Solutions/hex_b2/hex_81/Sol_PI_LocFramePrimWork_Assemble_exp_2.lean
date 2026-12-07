-- Prove2me | solution 2 for PI.LocFramePrimWork.Assemble_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:49.442978+00:00
-- url     : https://prove2.me/submissions/043ecfdc-b290-4cfa-b8dc-c871b1cda464

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_c4.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
theorem solution {r : ℕ} (a : Fin r) :
    (-((r : ℤ) - ((a : ℕ) : ℤ))) = -(((r - (a : ℕ) : ℕ)) : ℤ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
