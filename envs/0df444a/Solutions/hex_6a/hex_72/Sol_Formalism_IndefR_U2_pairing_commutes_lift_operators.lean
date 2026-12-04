-- Prove2me | solution 1 for Formalism.IndefR.U2.pairing_commutes_lift_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:32:17.851153+00:00
-- url     : https://prove2.me/submissions/895600d2-546e-499c-abcf-0c53b8056899

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_8b.hex_e9.Thm_Formalism_IndefR_U2_lift_operators_embedding
import Theorems.hex_52.hex_d0.Thm_Formalism_IndefR_U2_ext_jL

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
theorem _root_.solution {s : ℕ} (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (j : Fin m) : PairCommF (liftHeckeOperators A3 X j) := by
  intro i i'
  refine ext_jL hK j fun x => ?_
  have hc : Commute ((A3.liftI j A3.A.fam.μ0).opAll i) ((A3.liftI j A3.A.fam.μ0).opAll i') :=
    (hok.lifts j A3.A.fam.μ0).comm i i'
  have e : (A3.liftI j A3.A.fam.μ0).opAll i ((A3.liftI j A3.A.fam.μ0).opAll i' x) =
      (A3.liftI j A3.A.fam.μ0).opAll i' ((A3.liftI j A3.A.fam.μ0).opAll i x) := LinearMap.congr_fun hc.eq x
  show liftHeckeOperators A3 X j i (liftHeckeOperators A3 X j i' (X.jL j A3.A.fam.μ0 x)) = liftHeckeOperators A3 X j i' (liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 x))
  calc liftHeckeOperators A3 X j i (liftHeckeOperators A3 X j i' (X.jL j A3.A.fam.μ0 x))
      = liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i' x)) :=
        congrArg _ (lift_operators_embedding hK j i' x)
    _ = X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i ((A3.liftI j A3.A.fam.μ0).opAll i' x)) :=
        lift_operators_embedding hK j i _
    _ = X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i' ((A3.liftI j A3.A.fam.μ0).opAll i x)) := congrArg _ e
    _ = liftHeckeOperators A3 X j i' (X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i x)) := (lift_operators_embedding hK j i' _).symm
    _ = liftHeckeOperators A3 X j i' (liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 x)) := congrArg _ (lift_operators_embedding hK j i x).symm
end Formalism.IndefR.U2
