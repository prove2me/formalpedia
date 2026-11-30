-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.apex_mem_aMQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:33:50.847337+00:00
-- url     : https://prove2.me/submissions/a28ef0bc-8c90-4bf3-b69e-a745cb07a33f

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_87.hex_6c.Thm_GlobalTheory_Chamber_DampedCone_orth_mono
import Theorems.hex_d2.hex_38.Thm_GlobalTheory_Chamber_DampedCone_apex_mem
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
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (hSP : S ⊆ P) (hRS : R ⊆ S) (Y : A0 k) : pr S Y - pr R Y ∈ aMQ (aP P) R :=
  ⟨vecSpan_mono hSP (apex_mem hRS Y), by
    rw [show pr S Y - pr R Y = (Y - pr R Y) - (Y - pr S Y) by abel]
    exact sub_mem (Submodule.sub_starProjection_mem_orthogonal _)
      (orth_mono hRS (Submodule.sub_starProjection_mem_orthogonal _))⟩
end GlobalTheory.Chamber.DampedCone
