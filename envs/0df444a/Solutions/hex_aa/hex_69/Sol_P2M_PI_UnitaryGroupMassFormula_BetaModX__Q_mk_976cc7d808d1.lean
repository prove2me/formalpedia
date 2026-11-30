-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_mk_976cc7d808d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:24.41605+00:00
-- url     : https://prove2.me/submissions/826c7a70-e9a5-48d5-8de1-7c4047062ca0

import Mathlib
import Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
import Definitions.hex_93.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MapEqOfIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution {T' : E} (F' : LFlag S r T') (γ : S.V ≃ₗ[E] S.V) (hU : ∀ v, γ v ∈ Uo F' ↔ v ∈ Uo F')
    (hX : ∀ v, γ v ∈ Xsp F' ↔ v ∈ Xsp F') (a : Uo F') :
    γQ F' γ hU hX (Submodule.Quotient.mk a) = Submodule.Quotient.mk (γU F' γ hU a) := rfl
end PI.UnitaryGroupMassFormula.BetaModX
