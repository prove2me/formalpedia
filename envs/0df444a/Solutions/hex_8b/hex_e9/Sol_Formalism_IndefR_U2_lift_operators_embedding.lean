-- Prove2me | solution 1 for Formalism.IndefR.U2.lift_operators_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:17:51.11767+00:00
-- url     : https://prove2.me/submissions/bd1a6614-1cca-48b3-90f4-fe6f38930715

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
namespace Formalism.IndefR.U2
theorem _root_.solution (hK : X.KFormL) (j : Fin m) (i : (A3.liftI j A3.A.fam.μ0).OpIx) (x : A3.fam3.amb3.FL j A3.A.fam.μ0) :
    liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 x) = X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i x) :=
  (X.jL_opL hK j A3.A.fam.μ0 (Sum.inl i) x).symm
end Formalism.IndefR.U2
