-- Prove2me | solution 1 for GlobalTheory.HCF.expCurve_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:14:42.049125+00:00
-- url     : https://prove2.me/submissions/5edd321e-8485-4564-9059-98395f8c0cb9

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_CuspRep_expU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace GlobalTheory.HCF
theorem _root_.solution (s t : ℝ) : expCurve E a (s + t) = expCurve E a s * expCurve E a t := by
  unfold expCurve
  rw [add_smul, expU_add, map_mul, map_mul]
end GlobalTheory.HCF
