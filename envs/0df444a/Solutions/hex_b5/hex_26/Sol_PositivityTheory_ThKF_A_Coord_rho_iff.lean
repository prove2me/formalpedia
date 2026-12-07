-- Prove2me | solution 1 for PositivityTheory.ThKF.A.Coord.rho_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:25.828579+00:00
-- url     : https://prove2.me/submissions/fd9681f0-35ad-4c1a-8a1c-8c5dffb986f8

import Mathlib
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
import Theorems.hex_b0.hex_9c.Thm_PositivityTheory_ThKF_A_Coord_S_apply
import Theorems.hex_f1.hex_84.Thm_PositivityTheory_ThKF_A_Coord_schr_coord
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.ThKF.A.Coord
variable (C : Coord F κ)
namespace PositivityTheory.ThKF.A.Coord
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w) (f g : SInf F κ) :
    ⇑(C.S g) = rhoFun w (C.S f) ↔ ⇑g = schrInf F ψ (C.P w) f :=
  ⟨fun h => funext fun y => by
    obtain ⟨x, rfl⟩ := C.Q.surjective y
    rw [C.schr_coord hψ]
    exact congrFun h x, fun h => funext fun x => by rw [S_apply, h, C.schr_coord hψ]; rfl⟩
end PositivityTheory.ThKF.A.Coord
