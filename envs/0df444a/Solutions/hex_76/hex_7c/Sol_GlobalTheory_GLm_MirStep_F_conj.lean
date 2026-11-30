-- Prove2me | solution 1 for GlobalTheory.GLm.MirStep.F_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:26:19.024091+00:00
-- url     : https://prove2.me/submissions/daae19cf-6163-4cf1-812d-020b4cfd0c47

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_GLm_MirStep_inMir_Em
import Theorems.hex_f6.hex_bf.Thm_GlobalTheory_GLm_MirStep_E_inv
import Theorems.hex_0d.hex_02.Thm_GlobalTheory_GLm_MirStep_E_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace GlobalTheory.GLm.MirStep
theorem _root_.solution {F : Gn g (m + 1) → ℂ} (hF : IsMirClass F) (h k : Gn g m) (v w) :
    F (E (k⁻¹ * h * k) (((k⁻¹ : Gn g m) : Mt g m) *ᵥ ((h : Mt g m) *ᵥ w + v - w))) = F (E h v) := by
  rw [← E_conj]
  have := hF (E k w)⁻¹ (E h v) (by rw [E_inv]; exact inMir_Em _ _) (inMir_Em _ _)
  rwa [inv_inv] at this
end GlobalTheory.GLm.MirStep
