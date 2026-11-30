-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.herm_Wb_XstJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:37:43.356166+00:00
-- url     : https://prove2.me/submissions/c397c78f-4e63-467d-b292-753382a97674

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_73.hex_b8.Thm_GlobalTheory_Amp_NfMid_herm_es
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_Amp_NfMid_inWb_iff
import Theorems.hex_80.hex_ff.Thm_GlobalTheory_Amp_NfMid_herm_span_zero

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}
namespace GlobalTheory.Amp.NfMid
theorem _root_.solution {j : ℕ} {w u : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (hu : u ∈ XstJ k r j) :
    herm (Hpk k r) w u = 0 := by
  refine herm_span_zero ?_ hu
  rintro _ ⟨a, rfl⟩
  rw [herm_es]; exact ((inWb_iff w).1 hw _).1
end GlobalTheory.Amp.NfMid
