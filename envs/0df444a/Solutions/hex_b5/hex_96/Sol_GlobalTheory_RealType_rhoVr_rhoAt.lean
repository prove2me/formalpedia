-- Prove2me | solution 1 for GlobalTheory.RealType.rhoVr_rhoAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:52:24.136479+00:00
-- url     : https://prove2.me/submissions/289c1baa-ed5e-4885-b753-94fa8cb21c34

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_RealType_rhoK_rhoFr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {U : Set T} (θ : InfFam D) (N : Std G U) (X : Node)
namespace GlobalTheory.RealType
theorem _root_.solution (g : GA D (G.V X)) (v : VV ℂ (wt G X)) : rhoVr (tauE D) (wt G X) (N.fr X) (rhoAt θ N X g v) =
    rhoFr θ _ (wt G X) 1 g (rhoVr (tauE D) (wt G X) (N.fr X) v) := rhoK_rhoFr θ _ _ _ g v
end GlobalTheory.RealType
