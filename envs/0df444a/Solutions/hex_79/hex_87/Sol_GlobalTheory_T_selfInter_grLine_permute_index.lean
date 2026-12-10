-- Prove2me | solution 1 for GlobalTheory.T.selfInter_grLine_permute_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:18.287791+00:00
-- url     : https://prove2.me/submissions/fe40fd95-4909-4e9a-98ca-283f407125cb

import Mathlib
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndexStatement
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_FlagZ_isSelfInter_comb_grLine_perm
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ) (σ : Equiv.Perm ι) (n : ι × Fin N → ℤ) (a : ℝ), (comb (grLine (ι := ι) (N := N)) n).IsSelfInter a → (comb (grLine (ι := ι) (N := N)) fun x => n (σ x.1, x.2)).IsSelfInter a := by
  first | exact @GlobalTheory.FlagZ.isSelfInter_comb_grLine_perm | exact GlobalTheory.FlagZ.isSelfInter_comb_grLine_perm | (intros; apply GlobalTheory.FlagZ.isSelfInter_comb_grLine_perm <;> assumption)
end _root_.GlobalTheory.T
