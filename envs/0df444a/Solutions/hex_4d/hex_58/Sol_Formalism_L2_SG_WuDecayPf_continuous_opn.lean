-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.continuous_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:25.630813+00:00
-- url     : https://prove2.me/submissions/e94a8536-8ba7-43d0-85a2-869937130729

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution {n : ℕ} : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => opn A) := by
  unfold opn
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  exact continuous_norm.comp L.continuous_of_finiteDimensional
end Formalism.L2.SG.WuDecayPf
