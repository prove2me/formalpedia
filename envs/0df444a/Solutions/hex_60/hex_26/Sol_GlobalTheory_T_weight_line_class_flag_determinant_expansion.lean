-- Prove2me | solution 1 for GlobalTheory.T.weight_line_class_flag_determinant_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:35.335081+00:00
-- url     : https://prove2.me/submissions/7dbed9f4-121f-4259-8a57-facfdbd737b6

import Mathlib
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineClassFlagDeterminantExpansion
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
import Definitions.hex_8f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineClassFlagDeterminantExpansionStatement
import Theorems.hex_70.hex_6f.Thm_GlobalTheory_FlagZ_AbelSum_icls_wtLine_eq_abel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (lam : ι → Fin N → ℤ), ∃ e₀ e₁ : ι → ℤ, (wtLine lam).icls = ∑ x : ι × Fin (N + 1), abelExp lam x • (flDet x.1 x.2 : GlobalTheory.HermLB (flStr ι N)).icls + ∑ τ, (e₀ τ • (flDet τ 0 : GlobalTheory.HermLB (flStr ι N)).icls + e₁ τ • (flDet τ (Fin.last N) : GlobalTheory.HermLB (flStr ι N)).icls) := by
  first | exact @GlobalTheory.FlagZ.AbelSum.icls_wtLine_eq_abel | exact GlobalTheory.FlagZ.AbelSum.icls_wtLine_eq_abel | (intros; apply GlobalTheory.FlagZ.AbelSum.icls_wtLine_eq_abel <;> assumption)
end _root_.GlobalTheory.T
