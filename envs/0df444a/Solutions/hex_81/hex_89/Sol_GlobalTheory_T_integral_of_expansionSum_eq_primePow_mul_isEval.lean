-- Prove2me | solution 1 for GlobalTheory.T.integral_of_expansionSum_eq_primePow_mul_isEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:09:06.048206+00:00
-- url     : https://prove2.me/submissions/5d118497-d6f3-4bb9-b457-c5d49f915789

import Mathlib
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOfExpansionSumEqPrimePowMulIsEval
import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_77.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOfExpansionSumEqPrimePowMulIsEvalStatement
import Theorems.hex_9f.hex_fb.Thm_GlobalTheory_GeoFix_Divide_divide_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (a : Fin d → Lau p), (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) → ∀ (v : ℕ) (o : Ω), IsInt p o → ∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t)) = (p : Ω) ^ v * o → ∃ (c : ℤ → Ω) (x' : Ω), Ev ψ c o x' := by
  first | exact @GlobalTheory.GeoFix.Divide.divide_ev | exact GlobalTheory.GeoFix.Divide.divide_ev | (intros; apply GlobalTheory.GeoFix.Divide.divide_ev <;> assumption)
end _root_.GlobalTheory.T
