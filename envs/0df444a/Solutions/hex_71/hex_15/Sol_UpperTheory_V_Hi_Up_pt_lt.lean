-- Prove2me | solution 1 for UpperTheory.V.Hi.Up.pt_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:16:31.87222+00:00
-- url     : https://prove2.me/submissions/44c2e558-f90b-4f56-afba-71e75c16ff67

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_0f.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PtLt
import Definitions.hex_28.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_PtSmall
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e7.hex_74.Thm_UpperTheory_Reformulated_B_Gs4b_pt_lt
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
variable {l : ℕ} [Fact l.Prime] {c : Coef l}
variable {R : Type} [CommRing R] [Algebra c.O R]
namespace UpperTheory.V.Hi.Up
theorem _root_.solution [IsLocalRing R] (y : R →ₐ[c.O] Qbar l) (a : R) (ha : a ∈ maximalIdeal R) : ‖y a‖ < 1 :=
  _root_.UpperTheory.Reformulated.B.Gs4b.pt_lt y a ha
end UpperTheory.V.Hi.Up
