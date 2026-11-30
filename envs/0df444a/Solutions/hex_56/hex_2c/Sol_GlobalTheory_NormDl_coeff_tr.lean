-- Prove2me | solution 1 for GlobalTheory.NormDl.coeff_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:33.123438+00:00
-- url     : https://prove2.me/submissions/a8cf7aa3-66c8-4a69-b6bd-f445b3dd6cf1

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_e3.hex_10.Thm_GlobalTheory_NormDl_coeff_subHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution (j : ℚ) (φ : HahnSeries ℚ Ω) (r : ℚ) :
    (subHom ε j 1 φ).coeff r = eOm ε (r * j) * φ.coeff r := by
  rw [coeff_subHom, Nat.cast_one, one_mul]
end GlobalTheory.NormDl
