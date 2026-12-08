-- Prove2me | solution 1 for GlobalTheory.T.exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:34.224486+00:00
-- url     : https://prove2.me/submissions/e682339f-daa1-4b2e-863c-506a9cd502f9

import Mathlib
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_finPart_eq_one_mul_inv_mem
import Theorems.hex_af.hex_17.Thm_GlobalTheory_HeckeSplitGen_FinF_exists_finPart_eq_one_mul_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (N : ℕ), 0 < N → ∀ x : (AF F ⊗[F] E)ˣ, ∃ z : (AF F ⊗[F] E)ˣ, finPartF F E (z : AF F ⊗[F] E) = 1 ∧ x * z⁻¹ ∈ GlobalTheory.HeckeSplitGen.grpHF σ N := by
  first | exact @GlobalTheory.HeckeSplitGen.FinF.exists_finPart_eq_one_mul_inv_mem | exact GlobalTheory.HeckeSplitGen.FinF.exists_finPart_eq_one_mul_inv_mem | (intros; apply GlobalTheory.HeckeSplitGen.FinF.exists_finPart_eq_one_mul_inv_mem <;> assumption)
end _root_.GlobalTheory.T
