-- Prove2me | solution 1 for Formalism.IndefR.Tow.OrbStPf.mem_span_smoothVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:43.727607+00:00
-- url     : https://prove2.me/submissions/4880bf93-0f1d-4b8f-bab6-6546998b94e9

import Definitions.hex_6a.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_DifferentiableUpdate
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Theorems.hex_b6.hex_e1.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_zero
import Theorems.hex_da.hex_1e.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_add
import Theorems.hex_5c.hex_1f.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) (Lie U : Set (Matrix (Fin n) (Fin n) ℂ))
variable {ρ Lie}
namespace Formalism.IndefR.Tow.OrbStPf
theorem _root_.solution {a : E} : a ∈ Submodule.span ℂ {w | SmoothVec Lie ρ w} ↔ SmoothVec Lie ρ a := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact smoothVec_zero
    | add x y _ _ hx hy => exact smoothVec_add hx hy
    | smul c x _ hx => exact smoothVec_smul c hx
  · intro h
    exact Submodule.subset_span h
end Formalism.IndefR.Tow.OrbStPf
