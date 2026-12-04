-- Prove2me | solution 1 for GlobalTheory.RealType.realFr_toInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:04.199424+00:00
-- url     : https://prove2.me/submissions/9c3ae362-8634-409a-a99d-7c3500cecc12

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin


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
variable (θ : InfFam D) (V : HSp D) (lam : D.what₂.Tau → DomWeight V.rank) (B : D.what₂.Tau → GL (Fin V.rank) ℂ)
variable {V}
namespace GlobalTheory.RealType
theorem _root_.solution (g : GA D V) : realFr θ V B (toInf V g) = realFr θ V B g := by
  conv_rhs => rw [← GlobalTheory.AutMult.toInf_mul_toFin g, map_mul, realFr_fin θ B (toFin V g).2, mul_one]
end GlobalTheory.RealType
