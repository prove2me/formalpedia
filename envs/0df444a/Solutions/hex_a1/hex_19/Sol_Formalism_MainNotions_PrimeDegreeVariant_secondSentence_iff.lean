-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.secondSentence_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:12.044246+00:00
-- url     : https://prove2.me/submissions/4c960e3a-7a8b-4afe-a13c-004e8f19386a

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (D : D7) : Formalism.MainNotions.ArithmeticCylinders.adm3 D ↔
    (∀ (τ : ℂ ≃+* ℂ) (k : Fin 2) (f : Polynomial (ZMod (D.host.g k))), Formalism.MainNotions.ArithmeticCylinders.IsLabel D k f →
      (D.ntypes.eSer k f).coeff.mapRange τ (map_zero τ) =
        (D.ntypes.eSer k (Formalism.MainNotions.ArithmeticCylinders.labAct D τ k f)).coeff) ∧ ErrorFirstTermSize D := by
  exact Iff.rfl
end Formalism.MainNotions.PrimeDegreeVariant
