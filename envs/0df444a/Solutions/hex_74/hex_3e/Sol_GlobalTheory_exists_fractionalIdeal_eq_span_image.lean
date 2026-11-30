-- Prove2me | solution 1 for GlobalTheory.exists_fractionalIdeal_eq_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:47:58.347052+00:00
-- url     : https://prove2.me/submissions/3a991f71-59d2-4854-ad35-29ac44d458aa

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_b5.hex_b9.Thm_GlobalTheory_absNorm_extendedHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
namespace GlobalTheory
theorem _root_.solution (τ : E →+* L) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) :
    ∃ 𝔠 : FractionalIdeal (𝓞 L)⁰ L, 𝔠 ≠ 0 ∧ (𝔠 : Submodule (𝓞 L) L) = Submodule.span (𝓞 L) (τ '' 𝔞) ∧
      Real.log (FractionalIdeal.absNorm 𝔠) / finrank ℚ L = Real.log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E := by
  let _ := τ.toAlgebra
  refine ⟨FractionalIdeal.extendedHom L (𝓞 L) 𝔞, by rwa [Ne, FractionalIdeal.extendedHom_eq_zero_iff],
    FractionalIdeal.coe_extendedHom_eq_span L (𝓞 L) 𝔞, ?_⟩
  have h1 : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  rw [absNorm_extendedHom, Rat.cast_pow, Real.log_pow, ← finrank_mul_finrank ℚ E L, Nat.cast_mul]
  field_simp
end GlobalTheory
