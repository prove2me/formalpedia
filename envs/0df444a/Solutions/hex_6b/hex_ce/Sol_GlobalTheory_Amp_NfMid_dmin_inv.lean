-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.dmin_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:06:06.80712+00:00
-- url     : https://prove2.me/submissions/5f53fea1-abaa-4474-b6ff-9942170c1d4b

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_83.hex_c6.Thm_GlobalTheory_Amp_NfMid_zhat_inv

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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) {g : Mat k r} (hg : g ∈ GG k r) (l : Fin (r + 2)) :
    ‖Dmin k r z' z g⁻¹ l‖ = ‖Dmin k r z z' g l‖ := by
  unfold Dmin
  rw [zhat_inv z z' hg, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, norm_star]
end GlobalTheory.Amp.NfMid
