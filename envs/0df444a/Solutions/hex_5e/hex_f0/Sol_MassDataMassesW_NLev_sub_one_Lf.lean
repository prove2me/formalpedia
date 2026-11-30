-- Prove2me | solution 1 for MassDataMassesW.NLev.sub_one_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:22.109628+00:00
-- url     : https://prove2.me/submissions/0e59ed14-6a6c-4fe3-b3dd-b0d4337028c6

import Mathlib
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MassDataMassesW MassDataMassesW.NLev
variable {I : AutInst}
namespace MassDataMassesW.NLev
theorem _root_.solution {M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)} (hM : ∀ v ∈ I.Lf, M *ᵥ v ∈ I.Lf) :
    ∀ v ∈ I.Lf, (M - 1) *ᵥ v ∈ I.Lf := by
  intro v hv
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact I.Lf.sub_mem (hM v hv) hv
end MassDataMassesW.NLev
