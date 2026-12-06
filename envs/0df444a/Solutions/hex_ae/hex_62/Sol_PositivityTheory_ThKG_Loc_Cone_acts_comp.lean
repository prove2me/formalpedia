-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.acts_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:07.975369+00:00
-- url     : https://prove2.me/submissions/3ab57eb2-cd70-4970-8575-5164c656a294

import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {R : Type} [Zero R] {ev : AF F → R} {S S' : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ} {φ φ₁ φ₂ : (κ → R) → ℂ}
    (hS : ∀ Φ ∈ schA F κ, S Φ ∈ schA F κ) (h : Acts ev S φ φ₁) (h' : Acts ev S' φ₁ φ₂) : Acts ev (fun Φ => S' (S Φ)) φ φ₂ := fun r hr => by
  show S' (S _) = _
  rw [h r hr]
  exact h' r ⟨hr.1, h r hr ▸ hS _ hr.2⟩
end PositivityTheory.ThKG.Loc.Cone
