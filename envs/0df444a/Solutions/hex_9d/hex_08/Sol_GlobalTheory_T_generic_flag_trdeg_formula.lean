-- Prove2me | solution 1 for GlobalTheory.T.generic_flag_trdeg_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:12.805458+00:00
-- url     : https://prove2.me/submissions/3c8740a4-6acf-4a98-8800-4820bded2d9a

import Mathlib
import Definitions.hex_60.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormula
import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ca.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormulaStatement
import Theorems.hex_90.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_FlagTrdeg_trdeg_of_isGenericFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [Algebra Ω₀ Ω] (E : Type) [AddCommGroup E] [Module Ω₀ E] (E' : Type) [AddCommGroup E'] [Module Ω E'] (j : E →+ E') (S : Type) [Fintype S] (r : S → ℕ) (V : S → Submodule Ω₀ E) (b₀ : ∀ σ, Fin (r σ) → E') (d : ℕ), IsGenericFlag (Ω' := Ω) j V b₀ d → Algebra.trdeg Ω₀ Ω = ((∑ σ, r σ * (r σ - 1) / 2 : ℕ) : Cardinal) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagTrdeg.trdeg_of_isGenericFlag | exact GlobalTheory.CompanionTheory.Ar.FlagTrdeg.trdeg_of_isGenericFlag | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagTrdeg.trdeg_of_isGenericFlag <;> assumption)
end _root_.GlobalTheory.T
