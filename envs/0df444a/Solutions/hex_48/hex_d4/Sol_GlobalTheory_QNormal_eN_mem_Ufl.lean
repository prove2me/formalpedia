-- Prove2me | solution 1 for GlobalTheory.QNormal.eN_mem_Ufl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:46.418224+00:00
-- url     : https://prove2.me/submissions/b3184548-887a-4ac6-8be9-13d5ec626a5a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Theorems.hex_22.hex_25.Thm_GlobalTheory_QNormal_mem_Ufl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.QNormal
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K]
variable {F : Type} [Field F] {n c : ℕ}
namespace GlobalTheory.QNormal
theorem _root_.solution {i s : ℕ} (h : s < n + i) : Loc.eN F (n + c) s ∈ Loc.Ufl F n c i :=
  mem_Ufl.2 fun l hl => by
    unfold Loc.eN
    rw [if_neg (by omega)]
end GlobalTheory.QNormal
