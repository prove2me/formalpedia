-- Prove2me | solution 1 for GlobalTheory.T.charpoly_coeffs_valued_bounded_on_compact_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:59.307631+00:00
-- url     : https://prove2.me/submissions/dd946d8f-0c8d-4754-b5cd-d7092ba260ef

import Mathlib
import Definitions.hex_63.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGL
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_6e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGLStatement
import Theorems.hex_70.hex_fe.Thm_GlobalTheory_CharpolyBound_bound
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (C : Set (GLw n w)), IsCompact C → ∃ B : WithZero (Multiplicative ℤ), ∀ g ∈ C, (∀ k, Valued.v (g.val.charpoly.coeff k) ≤ B) ∧ Valued.v ((g.val.charpoly.coeff 0)⁻¹) ≤ B := by
  first | exact @GlobalTheory.CharpolyBound.bound | exact GlobalTheory.CharpolyBound.bound | (intros; apply GlobalTheory.CharpolyBound.bound <;> assumption)
end _root_.GlobalTheory.T
