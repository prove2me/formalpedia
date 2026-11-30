-- Prove2me | solution 1 for GlobalTheory.UnipFlagCore.inv_mul_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:09.08139+00:00
-- url     : https://prove2.me/submissions/c0e612e4-5b7f-4e67-9c09-ba7a749ecee0

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_b9.hex_b3.Thm_GlobalTheory_UnipFlagCore_gram_mul_inv
import Theorems.hex_98.hex_05.Thm_GlobalTheory_AutFunCompare_gram_mul_inv
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ
namespace GlobalTheory.UnipFlagCore
theorem _root_.solution : J⁻¹.map (inclR (F := F) (AF F)) * J.map (inclR (F := F) (AF F)) = 1 :=
  mul_eq_one_comm.1 (gram_mul_inv hσ hJ)
end GlobalTheory.UnipFlagCore
