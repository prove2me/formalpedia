-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.finrank_aMQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:10.67277+00:00
-- url     : https://prove2.me/submissions/6cff1f14-a3d6-4840-8385-54b411088c55

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_a8.hex_09.Thm_GlobalTheory_Chamber_DampedCone_finrank_aP
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P R : Finset (SV k)} (h : IsPar P) (e : R ⊆ P) :
    Module.finrank ℝ (aMQ (aP P) R) + R.card = P.card := by
  have := Submodule.finrank_add_inf_finrank_orthogonal (vecSpan_mono e)
  rw [finrank_aP h, finrank_aP (h.mono e), inf_comm] at this
  rw [aMQ]; omega
end GlobalTheory.Chamber.DampedCone
