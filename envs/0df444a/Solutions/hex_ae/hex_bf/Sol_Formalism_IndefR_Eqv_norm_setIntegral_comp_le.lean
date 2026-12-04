-- Prove2me | solution 1 for Formalism.IndefR.Eqv.norm_setIntegral_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:35.524733+00:00
-- url     : https://prove2.me/submissions/5b376577-a4b4-4a29-8e12-5086d9a2f3bb

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s < ⊤)
    {S T : HSp D} (φ : α → WO S T) (F : WO S T → ℂ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    ‖∫ x in s, F (φ x) ∂μ‖ ≤ (μ s).toReal * B := by
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => F (φ x)) hs (fun x _ => hB (φ x))
  rw [mul_comm]
  exact h
end Formalism.IndefR.Eqv
