-- Prove2me | solution 1 for GlobalTheory.Chain.VacVec.exists_isVacVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:55:05.369516+00:00
-- url     : https://prove2.me/submissions/97f6ee9c-e2b2-435c-ad81-77a940bae42c

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_bb.hex_2e.Thm_GlobalTheory_VacuumO_exists_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField
namespace GlobalTheory.Chain.VacVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
private theorem exists_isVacVec_of_isSelfDualC {V W : HSp D} {S S' : D.what₂.Tau → SPar} (ψ : AddChar (AF D.host.F) ℂ)
    (θ : InfFam D) (M : DSModel V S) (M' : DSModel W S') (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    (L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E))
    (hL : IsSelfDualC V L) (hL' : IsSelfDualC W L') : ∃ f, IsVacVec ψ θ M M' f := by
  obtain ⟨f, hne, hf⟩ := GlobalTheory.VacuumO.exists_ne_zero ψ θ hψ hθ V W (cart M) (cart M')
    (cart_isCartanInv M) (cart_isCartanInv M') L L' hL hL'
  have hone : (fun w => (1 : ℂ) * f w) = f := funext fun w => one_mul (f w)
  obtain ⟨hth, -, hvac⟩ := hf 1
  rw [hone] at hth hvac
  exact ⟨f, ⟨hth, hne, hvac⟩⟩
end GlobalTheory.Chain.VacVec
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.VacVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Chain.VacVec
theorem _root_.solution {V W : HSp D} {S S' : D.what₂.Tau → SPar} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (M : DSModel V S) (M' : DSModel W S') (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) :
    ∃ f, IsVacVec ψ θ M M' f :=
  exists_isVacVec_of_isSelfDualC ψ θ M M' hψ hθ _ _ (GlobalTheory.PlaceModel.isSelfDualC_latFrame V)
    (GlobalTheory.PlaceModel.isSelfDualC_latFrame W)
end GlobalTheory.Chain.VacVec
