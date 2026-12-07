-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UJClassMass.finE_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:18.07192+00:00
-- url     : https://prove2.me/submissions/c500fa21-62da-4d6f-9395-5f991f9ab83c

import Definitions.hex_d7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PSurjH
import Definitions.hex_ba.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_IsIntegralOfIntOE
import Definitions.hex_a0.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PSurjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory Matrix
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (x : E) : finE F E (inclR (AF F) x) = inclR (Af F) x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
