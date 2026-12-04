-- Prove2me | solution 1 for GlobalTheory.SpaceMove.is_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:03:36.936368+00:00
-- url     : https://prove2.me/submissions/ce4efa35-32fc-429b-ad1f-4630ec4c3840

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
import Theorems.hex_e4.hex_87.Thm_GlobalTheory_SpaceMove_weil_iff
import Theorems.hex_1b.hex_18.Thm_GlobalTheory_SpaceMove_vac_iff
import Theorems.hex_45.hex_5b.Thm_GlobalTheory_SpaceMove_weil_true_iff
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.SpaceMove
theorem _root_.solution {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Formalism.L2.DIV.Pl D.host.E)) :
    X.Is ψ θ α β νH S ↔ (triTo X).Is ψ θ α β νH S :=
  ⟨fun h => ⟨h.rank, h.rigA, h.rigA', h.rigW, fun t => (weil_true_iff ψ A WW _ _ _).1 (h.weil t),
      fun t => (weil_iff ψ A' WW _ _ _).1 (h.weil' t), (vac_iff ψ θ (GlobalTheory.Grid.neg A) WW _ _ _ _ _).1 h.isVac,
      (vac_iff ψ θ A' WW _ _ _ _ _).1 h.isVac', h.idem, h.expo, h.fst, h.snd, h.meas, h.meas'⟩,
    fun h => ⟨h.rank, h.rigA, h.rigA', h.rigW, fun t => (weil_true_iff ψ A WW _ _ _).2 (h.weil t),
      fun t => (weil_iff ψ A' WW _ _ _).2 (h.weil' t), (vac_iff ψ θ (GlobalTheory.Grid.neg A) WW _ _ _ _ _).2 h.isVac,
      (vac_iff ψ θ A' WW _ _ _ _ _).2 h.isVac', h.idem, h.expo, h.fst, h.snd, h.meas, h.meas'⟩⟩
end GlobalTheory.SpaceMove
