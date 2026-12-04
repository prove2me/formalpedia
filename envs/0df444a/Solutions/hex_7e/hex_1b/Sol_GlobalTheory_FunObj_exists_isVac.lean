-- Prove2me | solution 1 for GlobalTheory.FunObj.exists_isVac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:39.924801+00:00
-- url     : https://prove2.me/submissions/f15ce491-bb6c-404c-88cd-72f7f09532d7

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_91.hex_d3.Thm_GlobalTheory_ChiGrid_isSelfDualC_neg
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV
import Theorems.hex_e0.hex_30.Thm_GlobalTheory_GridWeil_sigOK_neg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.FunObj
theorem _root_.solution (W : G.Weil) {μ₀ : T} (hL : L.Is μ₀) {p : Pair T} (hp : p.InRange D.R.m) : ∃ f, W.IsVac p f := by
  have a := node_isV G hL hp
  have b := node_isV G hL hp.small
  have ca := W.cart_is _ hp
  have cb := W.cart_is _ hp.small
  cases p
  all_goals first
    | exact GlobalTheory.VacuumO.vacExists D _ _ W.ψ_std W.θ_is _ _ _ _ b.sigOK a.sigOK cb ca _ _ b.sd a.sd
    | exact GlobalTheory.VacuumO.vacExists D _ _ W.ψ_std W.θ_is _ _ _ _ (GlobalTheory.GridWeil.sigOK_neg a.sigOK) b.sigOK
        (fun τ => isCartanInv_neg (ca τ)) cb _ _ (isSelfDualC_neg a.sd) b.sd
end GlobalTheory.FunObj
