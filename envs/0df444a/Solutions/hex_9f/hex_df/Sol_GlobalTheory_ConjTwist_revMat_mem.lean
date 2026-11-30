-- Prove2me | solution 1 for GlobalTheory.ConjTwist.revMat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:33:40.019482+00:00
-- url     : https://prove2.me/submissions/2c95937b-50cf-4a63-ab18-61e576220114

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
import Theorems.hex_8c.hex_01.Thm_GlobalTheory_ConjTwist_mem_U_iff
import Theorems.hex_4a.hex_79.Thm_GlobalTheory_ConjTwist_revMat_mul_self
import Theorems.hex_ae.hex_3a.Thm_GlobalTheory_ConjTwist_revMat_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}
namespace GlobalTheory.ConjTwist
theorem _root_.solution : revMat k ∈ UJset (allPos k) := by
  rw [mem_U_iff, revMat_conjTranspose, revMat_mul_self]
end GlobalTheory.ConjTwist
