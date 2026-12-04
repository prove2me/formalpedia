-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Model.iotaO_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:39.824592+00:00
-- url     : https://prove2.me/submissions/07c3a2e8-caf0-4b1b-977e-b95b9384be7a

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution (N : NData R H what₂) (A : NAut N) (i : N.Loc) : Function.Injective (iotaO N A i) :=
  (((A.iotaQC i).toRingHom.comp (A.iotaQ i)).injective).comp (IsFractionRing.injective (N.O i) (FractionRing (N.O i)))
end GlobalTheory.CoefDuty.Model
