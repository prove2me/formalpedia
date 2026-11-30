-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:15.565132+00:00
-- url     : https://prove2.me/submissions/1f9c2f81-66d2-4177-9fb0-ff589047e0d1

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_fa.hex_2a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_dl_eq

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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (P : LFlag S r T' → Prop) :
    GFun Λ F P := by
  intro x y h
  have h' : DCRel Λ F x.1 y.1 := h
  show Formalism.MainNotions.S.Gflag F.fl x.1.fl = Formalism.MainNotions.S.Gflag F.fl y.1.fl
  unfold Formalism.MainNotions.S.Gflag
  rw [dl_eq Λ h', dl_eq Λ h']
end PI.TermAttrConst.UnitaryGroupMassFormula
