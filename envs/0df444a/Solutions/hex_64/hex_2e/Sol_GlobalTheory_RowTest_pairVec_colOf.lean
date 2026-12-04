-- Prove2me | solution 1 for GlobalTheory.RowTest.pairVec_colOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:31:45.863492+00:00
-- url     : https://prove2.me/submissions/a8021ac8-e1dc-453a-a8ab-dee0acd2a696

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_96.hex_36.Thm_GlobalTheory_CoefModel_rhoH_toHilb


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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (θ : InfFam D)
namespace GlobalTheory.RowTest
theorem _root_.solution (ξ : Module.Dual ℂ (coefPlus G θ).W) (Ψ : GLf G → WtSp G) :
    pairVec (coefPlus G θ) ξ (colOf θ Ψ) = scal θ (ξ ∘ₗ (GlobalTheory.CoefModel.toHilb (LaP G) (posDef_dual G)).toLinearMap) Ψ := by
  funext h
  exact congrArg ξ (GlobalTheory.CoefModel.rhoH_toHilb (LaP G) (posDef_dual G) _ _)
end GlobalTheory.RowTest
