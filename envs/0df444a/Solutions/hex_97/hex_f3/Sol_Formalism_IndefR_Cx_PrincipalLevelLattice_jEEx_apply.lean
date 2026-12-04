-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.jEEx_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:42:26.837588+00:00
-- url     : https://prove2.me/submissions/de4db308-5a04-426f-9fff-ea3df7a15101

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (σ : K →+* ℂ) (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    jEEx X cr b σ x = X.iC cr b Bs.μ0 (cpt σ x) := rfl
end Formalism.IndefR.Cx.PrincipalLevelLattice
