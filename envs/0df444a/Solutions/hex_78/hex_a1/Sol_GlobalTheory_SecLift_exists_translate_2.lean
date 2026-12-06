-- Prove2me | solution 2 for GlobalTheory.SecLift.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:12.393215+00:00
-- url     : https://prove2.me/submissions/43a11990-e421-4ce6-babd-162615a0ddd5

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Theorems.hex_dc.hex_83.Thm_GlobalTheory_SecLift_exists_lift_lin
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
open Formalism.IndefR.Lev
namespace GlobalTheory.SecLift
theorem _root_.solution {Γ W H : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [Module ℂ H]
    (e : H →ₗ[ℂ] (Γ → W)) (he : Function.Injective e) (a : ℂ) (k : Γ)
    (hu : ∀ y, ∃ y', (∀ h, e y' h = a • e y (h * k)) ∧ ‖y'‖ = ‖y‖) :
    ∃ b : H →ₗ[ℂ] H, (∀ y h, e (b y) h = a • e y (h * k)) ∧ ∀ y, ‖b y‖ = ‖y‖ := by
  obtain ⟨b, hb⟩ := exists_lift_lin e he (a • LinearMap.funLeft ℂ W (fun h => h * k) ∘ₗ e)
    fun y => (hu y).imp fun y' h => funext h.1
  have hb' : ∀ y h, e (b y) h = a • e y (h * k) := fun y h => congrFun (hb y) h
  refine ⟨b, hb', fun y => ?_⟩
  obtain ⟨y', h1, h2⟩ := hu y
  rw [← h2, he (funext fun h => (hb' y h).trans (h1 h).symm)]
end GlobalTheory.SecLift
