-- Prove2me | solution 1 for GlobalTheory.Amp.YInv.N_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:54.143883+00:00
-- url     : https://prove2.me/submissions/45726663-872f-43ee-8a3c-00414034f2de

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Theorems.hex_8b.hex_29.Thm_GlobalTheory_Amp_YInv_N_X
import Theorems.hex_d6.hex_3b.Thm_GlobalTheory_Amp_YInv_N_H

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}
namespace GlobalTheory.Amp.YInv
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {γ n₁ n₂ : Mat k r}
    (h₁ : n₁ ∈ Nset k r) (h₂ : n₂ ∈ Nset k r) {w : Fin (2 * r + k + 1) → ℂ}
    (hw : w ∈ Hcom k r z z' (n₁ * γ * n₂) ⊔ Xsp k r) : n₂ *ᵥ w ∈ Hcom k r z z' γ ⊔ Xsp k r := by
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 hw
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (N_H hz hz' h₁ h₂ hy) (N_X h₂ hx)
end GlobalTheory.Amp.YInv
